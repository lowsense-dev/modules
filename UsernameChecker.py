# meta developer: @angelmeowings
# scope: inline

import html
import logging
import re

from ataraxiatl.errors import (
    ChannelsAdminPublicTooMuchError,
    FloodWaitError,
    RPCError,
    UsernameInvalidError,
    UsernameNotOccupiedError,
    UsernameOccupiedError,
    UsernamePurchaseAvailableError,
)
from ataraxiatl.tl.functions.account import (
    CheckUsernameRequest as AccountCheckUsernameRequest,
    UpdateUsernameRequest as AccountUpdateUsernameRequest,
)
from ataraxiatl.tl.functions.channels import (
    CheckUsernameRequest as ChannelCheckUsernameRequest,
    CreateChannelRequest,
    UpdateUsernameRequest as ChannelUpdateUsernameRequest,
)
from ataraxiatl.tl.functions.contacts import ResolveUsernameRequest
from ataraxiatl.tl.types import InputChannelEmpty, Message, PeerChannel, PeerChat, PeerUser

from ataraxia import loader, utils
from ataraxia.inline.screens import Screen
from ataraxia.inline.types import InlineCall

__version__ = (1, 0, 0)

logger = logging.getLogger(__name__)

# Verified custom emoji IDs from https://t.me/addemoji/TgAndroidIcons
ICONS = {
    "search": (5874960879434338403, "🔎"),
    "check": (5776375003280838798, "✅"),
    "cross": (5778527486270770928, "❌"),
    "diamond": (5963312935148195483, "💎"),
    "user": (5771887475421090729, "👤"),
    "channel": (5771695636411847302, "📢"),
    "group": (5942877472163892475, "👥"),
    "refresh": (5839200986022812209, "🔄"),
    "warn": (5881702736843511327, "⚠️"),
    "ban": (5872829476143894491, "🚫"),
    "link": (5877465816030515018, "🔗"),
    "info": (5879785854284599288, "ℹ️"),
    "edit": (5879841310902324730, "✏️"),
    "web": (5879585266426973039, "🌐"),
    "plus": (5877219383691972108, "➕"),
}

_TG_URL_RE = re.compile(r"^(?:https?://)?(?:www\.)?(?:t\.me|telegram\.me)/", re.IGNORECASE)
_USERNAME_TOKEN_RE = re.compile(r"@?([A-Za-z][A-Za-z0-9_]{2,31})")


def _normalize_username(raw: str) -> str:
    text = (raw or "").strip()
    if not text:
        return ""
    text = _TG_URL_RE.sub("", text)
    text = text.split("?", 1)[0].split("#", 1)[0].strip("/")
    if "/" in text:
        text = text.split("/", 1)[0]
    if text.startswith("@"):
        text = text[1:]
    m = _USERNAME_TOKEN_RE.fullmatch(text)
    if m:
        return m.group(1)
    m = _USERNAME_TOKEN_RE.search(text)
    return m.group(1) if m else text.strip()


def _tg_emoji(name: str, premium: bool = True) -> str:
    eid, fallback = ICONS[name]
    if premium:
        return f'<tg-emoji emoji-id="{eid}">{fallback}</tg-emoji>'
    return fallback


class _SafeFormatDict(dict):
    def __missing__(self, key: str) -> str:
        return "{" + key + "}"


@loader.tds
class UsernameChecker(loader.Module):
    """Check Telegram username availability and claim it with rich tg-button-row UI"""

    strings = {
        "name": "UsernameChecker",
        "_cfg_channel_text": "Message sent to the created channel when claiming ({me}, {username}; empty to skip)",
        "_cfg_channel_about": "Channel description/bio when claiming ({me}, {username}; empty to skip)",
        "_cfg_channel_title": "Channel title when claiming ({me}, {username})",
        "usage": "{icon} Pass a username: <code>.un @username</code>",
        "title": "Username check",
        "field_username": "Username",
        "field_status": "Status",
        "field_account": "Account",
        "field_channel": "Channel",
        "field_holder": "Holder",
        "field_post": "Auto-post",
        "field_error": "Details",
        "status_free": "Available",
        "status_partial": "Partially available",
        "status_fragment": "Fragment (collectible)",
        "status_taken": "Occupied",
        "status_invalid": "Invalid",
        "status_flood": "FloodWait ({}s)",
        "status_error": "Error",
        "yes": "Free",
        "no": "Busy",
        "btn_claim_ch": "Claim channel",
        "btn_claim_acc": "Claim account",
        "btn_recheck": "Recheck",
        "btn_open": "Open",
        "btn_fragment": "Fragment",
        "toast_rechecked": "Updated",
        "toast_taken": "Username is no longer free",
        "toast_ch_ok": "Channel @{} created",
        "toast_acc_ok": "Account set to @{}",
        "claimed_ch_title": "Claimed on channel",
        "claimed_acc_title": "Claimed on account",
        "field_id": "Channel ID",
        "field_prev": "Previous",
        "field_now": "Current",
        "post_skipped": "disabled",
        "post_error": "failed: {}",
        "kind_user": "User",
        "kind_bot": "Bot",
        "kind_channel": "Channel",
        "kind_group": "Group",
        "err_too_many": "Too many public channels on this account",
        "err_flood": "FloodWait: wait {}s",
        "err_rpc": "{}: {}",
        "no_username": "(none)",
    }

    strings_ru = {
        "_cfg_channel_text": "Текст, который отправится в созданный канал при занятии ({me}, {username}; пусто — не отправлять)",
        "_cfg_channel_about": "Описание (bio) создаваемого канала ({me}, {username}; пусто — не ставить)",
        "_cfg_channel_title": "Название создаваемого канала ({me}, {username})",
        "usage": "{icon} Укажи юзернейм: <code>.un @username</code>",
        "title": "Проверка юзернейма",
        "field_username": "Юзернейм",
        "field_status": "Статус",
        "field_account": "Аккаунт",
        "field_channel": "Канал",
        "field_holder": "Владелец",
        "field_post": "Автопост",
        "field_error": "Детали",
        "status_free": "Свободен",
        "status_partial": "Частично свободен",
        "status_fragment": "Fragment (коллекционный)",
        "status_taken": "Занят",
        "status_invalid": "Некорректный",
        "status_flood": "FloodWait ({}с)",
        "status_error": "Ошибка",
        "yes": "Да",
        "no": "Нет",
        "btn_claim_ch": "Занять (тгк)",
        "btn_claim_acc": "Занять (акк)",
        "btn_recheck": "Обновить",
        "btn_open": "Открыть",
        "btn_fragment": "Fragment",
        "toast_rechecked": "Обновлено",
        "toast_taken": "Юзернейм уже недоступен",
        "toast_ch_ok": "Канал @{} создан",
        "toast_acc_ok": "Аккаунт обновлён на @{}",
        "claimed_ch_title": "Занято каналом",
        "claimed_acc_title": "Занято на аккаунт",
        "field_id": "ID канала",
        "field_prev": "Был",
        "field_now": "Стал",
        "post_skipped": "выключен",
        "post_error": "ошибка: {}",
        "kind_user": "Пользователь",
        "kind_bot": "Бот",
        "kind_channel": "Канал",
        "kind_group": "Группа",
        "err_too_many": "Лимит публичных каналов на аккаунте",
        "err_flood": "FloodWait: подожди {}с",
        "err_rpc": "{}: {}",
        "no_username": "(нет)",
    }

    def __init__(self):
        self.config = loader.ModuleConfig(
            loader.ConfigValue(
                "channel_text",
                "@{me}",
                lambda: self.strings["_cfg_channel_text"],
                validator=loader.validators.String(),
            ),
            loader.ConfigValue(
                "channel_about",
                "@{me}",
                lambda: self.strings["_cfg_channel_about"],
                validator=loader.validators.String(),
            ),
            loader.ConfigValue(
                "channel_title",
                "{username}",
                lambda: self.strings["_cfg_channel_title"],
                validator=loader.validators.String(),
            ),
        )

    def _format_template(self, template: str, username: str, me) -> str:
        raw = (template or "").strip()
        if not raw:
            return ""
        me_name = getattr(me, "username", None)
        if me_name:
            return raw.format_map(_SafeFormatDict(me=me_name, username=username))
        # Avoid producing "@None" when the account has no username set
        fallback = getattr(me, "first_name", "") or str(getattr(me, "id", ""))
        rendered = raw.replace("@{me}", fallback)
        return rendered.format_map(_SafeFormatDict(me=fallback, username=username))

    def _tap_icon(
        self,
        screen: Screen,
        label: str,
        callback,
        *args,
        icon_name: str,
        style: str = "link",
    ) -> str:
        """Build a <tg-button> callback with verified TgAndroidIcons custom emoji."""
        data = utils.rand(30)
        eid, fallback = ICONS[icon_name]
        btn = {
            "text": label if screen.premium else f"{fallback} {label}".strip(),
            "callback": callback,
            "args": args,
            "_callback_data": data,
            "force_me": True,
        }
        if style and style != "link":
            btn["style"] = style
        if screen.premium:
            btn["emoji_id"] = str(eid)
        screen.taps[data] = btn

        colored = style in {"primary", "success", "danger"}
        style_attr = f' style="{style}"' if style else ""
        if colored or not screen.premium:
            inner = f"{html.escape(fallback)} {html.escape(label)}"
        else:
            inner = f"{_tg_emoji(icon_name, True)} {html.escape(label)}"
        return f'<tg-button type="callback_data"{style_attr} data="{data}">{inner}</tg-button>'

    def _url_button(self, screen: Screen, label: str, url: str, icon_name: str) -> str:
        safe_url = html.escape(url, quote=True)
        mark = _tg_emoji(icon_name, screen.premium)
        return f'<tg-button type="url" style="link" url="{safe_url}">{mark} {html.escape(label)}</tg-button>'

    async def _inspect_username(self, username: str) -> dict:
        info = {
            "username": username,
            "status": "error",
            "acc_free": False,
            "ch_free": False,
            "fragment": False,
            "holder": None,
            "detail": "",
            "flood_seconds": 0,
        }

        # Check account availability
        try:
            info["acc_free"] = bool(
                await self.client(AccountCheckUsernameRequest(username=username))
            )
        except UsernamePurchaseAvailableError:
            info["fragment"] = True
            info["status"] = "fragment"
        except UsernameInvalidError:
            info["status"] = "invalid"
            return info
        except FloodWaitError as e:
            info["status"] = "flood"
            info["flood_seconds"] = e.seconds
            return info
        except UsernameOccupiedError:
            info["acc_free"] = False
        except RPCError as e:
            info["detail"] = f"{type(e).__name__}: {e}"

        # Check channel availability
        if not info["fragment"]:
            try:
                info["ch_free"] = bool(
                    await self.client(
                        ChannelCheckUsernameRequest(
                            channel=InputChannelEmpty(),
                            username=username,
                        )
                    )
                )
            except UsernamePurchaseAvailableError:
                info["fragment"] = True
                info["status"] = "fragment"
            except UsernameInvalidError:
                info["status"] = "invalid"
                return info
            except FloodWaitError as e:
                info["status"] = "flood"
                info["flood_seconds"] = e.seconds
                return info
            except UsernameOccupiedError:
                info["ch_free"] = False
            except RPCError as e:
                if not info["detail"]:
                    info["detail"] = f"{type(e).__name__}: {e}"

        if info["acc_free"] and info["ch_free"]:
            info["status"] = "free"
            return info
        if info["acc_free"] or info["ch_free"]:
            info["status"] = "partial"
            return info

        # Resolve current holder for occupied / Fragment usernames
        try:
            res = await self.client(ResolveUsernameRequest(username=username))
            peer = res.peer
            if isinstance(peer, PeerUser) and res.users:
                u = res.users[0]
                kind = self.strings["kind_bot"] if getattr(u, "bot", False) else self.strings["kind_user"]
                name = " ".join(
                    p for p in [getattr(u, "first_name", ""), getattr(u, "last_name", "")] if p
                ).strip() or str(u.id)
                info["holder"] = {"kind": kind, "name": name, "id": u.id, "icon": "user"}
            elif isinstance(peer, PeerChannel) and res.chats:
                c = res.chats[0]
                is_mega = bool(getattr(c, "megagroup", False))
                kind = self.strings["kind_group"] if is_mega else self.strings["kind_channel"]
                info["holder"] = {
                    "kind": kind,
                    "name": getattr(c, "title", None) or str(c.id),
                    "id": c.id,
                    "icon": "group" if is_mega else "channel",
                }
            elif isinstance(peer, PeerChat) and res.chats:
                c = res.chats[0]
                info["holder"] = {
                    "kind": self.strings["kind_group"],
                    "name": getattr(c, "title", None) or str(c.id),
                    "id": c.id,
                    "icon": "group",
                }
            if not info["fragment"]:
                info["status"] = "taken"
        except UsernameNotOccupiedError:
            if not info["fragment"]:
                info["status"] = "error" if info["detail"] else "taken"
        except UsernameInvalidError:
            info["status"] = "invalid"
        except FloodWaitError as e:
            info["status"] = "flood"
            info["flood_seconds"] = e.seconds
        except RPCError as e:
            if not info["fragment"]:
                info["status"] = "error"
                info["detail"] = f"{type(e).__name__}: {e}"

        if not info["fragment"] and info["status"] == "error" and not info["detail"]:
            info["status"] = "taken"

        return info

    def _build_screen(self, info: dict, me, notice: str | None = None) -> Screen:
        screen = self.inline.screen()
        prem = screen.premium
        username = info["username"]
        status = info["status"]

        status_map = {
            "free": ("check", self.strings["status_free"]),
            "partial": ("warn", self.strings["status_partial"]),
            "fragment": ("diamond", self.strings["status_fragment"]),
            "taken": ("ban", self.strings["status_taken"]),
            "invalid": ("cross", self.strings["status_invalid"]),
            "flood": ("warn", self.strings["status_flood"].format(info["flood_seconds"])),
            "error": ("cross", self.strings["status_error"]),
        }
        st_icon, st_text = status_map.get(status, ("info", status))

        screen.add(f"{_tg_emoji('search', prem)} <b>{self.strings['title']}</b>")

        rows = [
            [
                f"{_tg_emoji('link', prem)} {self.strings['field_username']}",
                f"<code>@{utils.escape_html(username)}</code>",
            ],
            [
                f"{_tg_emoji(st_icon, prem)} {self.strings['field_status']}",
                f"<b>{utils.escape_html(st_text)}</b>",
            ],
        ]

        if status in {"free", "partial"}:
            acc_lbl = (
                f"{_tg_emoji('check', prem)} {self.strings['yes']}"
                if info["acc_free"]
                else f"{_tg_emoji('cross', prem)} {self.strings['no']}"
            )
            ch_lbl = (
                f"{_tg_emoji('check', prem)} {self.strings['yes']}"
                if info["ch_free"]
                else f"{_tg_emoji('cross', prem)} {self.strings['no']}"
            )
            rows.append([f"{_tg_emoji('user', prem)} {self.strings['field_account']}", acc_lbl])
            rows.append([f"{_tg_emoji('channel', prem)} {self.strings['field_channel']}", ch_lbl])
            if info["ch_free"]:
                post_preview = self._format_template(self.config["channel_text"], username, me)
                rows.append([
                    f"{_tg_emoji('edit', prem)} {self.strings['field_post']}",
                    f"<code>{utils.escape_html(post_preview)}</code>"
                    if post_preview
                    else f"<i>{self.strings['post_skipped']}</i>",
                ])

        if info["holder"]:
            h = info["holder"]
            rows.append([
                f"{_tg_emoji(h['icon'], prem)} {self.strings['field_holder']}",
                f"{utils.escape_html(h['kind'])}: <b>{utils.escape_html(h['name'])}</b> "
                f"(<code>{h['id']}</code>)",
            ])

        if info["detail"]:
            rows.append([
                f"{_tg_emoji('info', prem)} {self.strings['field_error']}",
                f"<code>{utils.escape_html(info['detail'][:160])}</code>",
            ])

        screen.add(Screen.table(rows, keys=True))

        if notice:
            screen.add(f"{_tg_emoji('warn', prem)} <i>{utils.escape_html(notice)}</i>")

        # Rich <tg-button-row> actions
        action_btns = []
        if info["ch_free"]:
            action_btns.append(
                self._tap_icon(
                    screen,
                    self.strings["btn_claim_ch"],
                    self._claim_channel_cb,
                    username,
                    icon_name="channel",
                    style="success",
                )
            )
        if info["acc_free"]:
            action_btns.append(
                self._tap_icon(
                    screen,
                    self.strings["btn_claim_acc"],
                    self._claim_account_cb,
                    username,
                    icon_name="user",
                    style="primary",
                )
            )
        if action_btns:
            screen.add(Screen.row(*action_btns, align="left"))

        util_btns = [
            self._tap_icon(
                screen,
                self.strings["btn_recheck"],
                self._recheck_cb,
                username,
                icon_name="refresh",
                style="link",
            )
        ]
        if status in {"taken", "fragment"}:
            util_btns.append(
                self._url_button(screen, self.strings["btn_open"], f"https://t.me/{username}", "link")
            )
        if status == "fragment":
            util_btns.append(
                self._url_button(
                    screen,
                    self.strings["btn_fragment"],
                    f"https://fragment.com/username/{username}",
                    "diamond",
                )
            )
        screen.add(Screen.row(*util_btns, align="left"))

        screen.keyboard(screen.footer())
        return screen

    @loader.command(alias="uchk")
    async def uncmd(self, message: Message):
        """Check username availability and claim it with inline rich buttons"""
        raw = utils.get_args_raw(message)
        if not raw and message.is_reply:
            reply = await message.get_reply_message()
            raw = getattr(reply, "raw_text", "") or ""
        username = _normalize_username(raw)
        if not username:
            await utils.answer(message, self.strings["usage"].format(icon=_tg_emoji("info", True)))
            return

        me = await self.client.get_me()
        info = await self._inspect_username(username)
        screen = self._build_screen(info, me)
        await self.inline.form("", message, rich_html=screen, force_me=True)

    async def _recheck_cb(self, call: InlineCall, username: str):
        me = await self.client.get_me()
        info = await self._inspect_username(username)
        screen = self._build_screen(info, me)
        screen.toast = self.strings["toast_rechecked"]
        await self.inline.show(call, screen)

    async def _claim_channel_cb(self, call: InlineCall, username: str):
        me = await self.client.get_me()
        info = await self._inspect_username(username)
        if not info["ch_free"]:
            screen = self._build_screen(info, me, notice=self.strings["toast_taken"])
            screen.toast = self.strings["toast_taken"]
            await self.inline.show(call, screen)
            return

        title = self._format_template(self.config["channel_title"], username, me) or username
        about = self._format_template(self.config["channel_about"], username, me)
        post_text = self._format_template(self.config["channel_text"], username, me)

        try:
            created = await self.client(
                CreateChannelRequest(title=title[:128], about=about[:255], broadcast=True)
            )
            ch = created.chats[0]
            try:
                await self.client(ChannelUpdateUsernameRequest(channel=ch, username=username))
            except Exception:
                # Best-effort cleanup of empty channel if username claim fails
                try:
                    await self.client.delete_dialog(ch)
                except Exception:
                    pass
                raise
        except ChannelsAdminPublicTooMuchError:
            screen = self._build_screen(info, me, notice=self.strings["err_too_many"])
            screen.toast = self.strings["err_too_many"]
            await self.inline.show(call, screen)
            return
        except FloodWaitError as e:
            msg = self.strings["err_flood"].format(e.seconds)
            screen = self._build_screen(info, me, notice=msg)
            screen.toast = msg
            await self.inline.show(call, screen)
            return
        except RPCError as e:
            msg = self.strings["err_rpc"].format(type(e).__name__, e)
            screen = self._build_screen(info, me, notice=msg)
            screen.toast = type(e).__name__
            await self.inline.show(call, screen)
            return

        post_status = f"<i>{self.strings['post_skipped']}</i>"
        if post_text:
            try:
                await self.client.send_message(ch, post_text, parse_mode="html")
                post_status = f"<code>{utils.escape_html(post_text)}</code>"
            except Exception as e:
                post_status = utils.escape_html(self.strings["post_error"].format(f"{type(e).__name__}: {e}"))

        screen = self.inline.screen()
        prem = screen.premium
        screen.add(f"{_tg_emoji('check', prem)} <b>{self.strings['claimed_ch_title']}</b>")
        screen.add(
            Screen.table(
                [
                    [f"{_tg_emoji('channel', prem)} {self.strings['field_username']}", f"<code>@{utils.escape_html(username)}</code>"],
                    [f"{_tg_emoji('info', prem)} {self.strings['field_id']}", f"<code>{ch.id}</code>"],
                    [f"{_tg_emoji('edit', prem)} {self.strings['field_post']}", post_status],
                ],
                keys=True,
            )
        )
        screen.add(
            Screen.row(
                self._url_button(screen, self.strings["btn_open"], f"https://t.me/{username}", "link"),
                align="left",
            )
        )
        screen.keyboard(screen.footer())
        screen.toast = self.strings["toast_ch_ok"].format(username)
        await self.inline.show(call, screen)

    async def _claim_account_cb(self, call: InlineCall, username: str):
        me = await self.client.get_me()
        prev_un = getattr(me, "username", None)
        info = await self._inspect_username(username)
        if not info["acc_free"]:
            screen = self._build_screen(info, me, notice=self.strings["toast_taken"])
            screen.toast = self.strings["toast_taken"]
            await self.inline.show(call, screen)
            return

        try:
            await self.client(AccountUpdateUsernameRequest(username=username))
        except FloodWaitError as e:
            msg = self.strings["err_flood"].format(e.seconds)
            screen = self._build_screen(info, me, notice=msg)
            screen.toast = msg
            await self.inline.show(call, screen)
            return
        except RPCError as e:
            msg = self.strings["err_rpc"].format(type(e).__name__, e)
            screen = self._build_screen(info, me, notice=msg)
            screen.toast = type(e).__name__
            await self.inline.show(call, screen)
            return

        screen = self.inline.screen()
        prem = screen.premium
        screen.add(f"{_tg_emoji('check', prem)} <b>{self.strings['claimed_acc_title']}</b>")
        screen.add(
            Screen.table(
                [
                    [
                        f"{_tg_emoji('user', prem)} {self.strings['field_prev']}",
                        f"<code>@{utils.escape_html(prev_un)}</code>"
                        if prev_un
                        else f"<i>{self.strings['no_username']}</i>",
                    ],
                    [
                        f"{_tg_emoji('link', prem)} {self.strings['field_now']}",
                        f"<code>@{utils.escape_html(username)}</code>",
                    ],
                ],
                keys=True,
            )
        )
        screen.add(
            Screen.row(
                self._url_button(screen, self.strings["btn_open"], f"https://t.me/{username}", "link"),
                align="left",
            )
        )
        screen.keyboard(screen.footer())
        screen.toast = self.strings["toast_acc_ok"].format(username)
        await self.inline.show(call, screen)
