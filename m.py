import os
import re
import sys # Added for exiting on critical error
import sqlite3
import pytz
import asyncio
import logging
import traceback
import threading
from functools import wraps
from datetime import datetime, time, timedelta
from telegram import Update, ChatPermissions, Chat, ChatMemberUpdated
from telegram.constants import ChatMemberStatus, ParseMode
from telegram.ext import Application, CommandHandler, MessageHandler, filters, ContextTypes, ChatMemberHandler
from telegram.error import BadRequest, RetryAfter
from telegram import LinkPreviewOptions
import multiprocessing
import requests

def extract_status_id(link: str) -> str | None:
    match = re.search(r'/status/(\d+)', link)
    return match.group(1) if match else None

def get_x_username_accurately(link: str) -> str:
    status_id = extract_status_id(link)
    if not status_id:
        return "unknown"

    # 1. Try oEmbed Logic (to get the real @username)
    dummy_url = f"https://twitter.com/any/status/{status_id}"
    oembed_url = f"https://publish.twitter.com/oembed?url={dummy_url}&omit_script=1"

    try:
        response = requests.get(oembed_url, timeout=5, headers={"User-Agent": "Mozilla/5.0"})
        if response.status_code == 200:
            data = response.json()
            author_url = data.get("author_url", "")
            if author_url:
                return author_url.split("/")[-1].lower()
    except Exception:
        pass

    # 2. Try Regex Fallback (extract from URL if present)
    quick_match = re.search(r'(?:twitter\.com|x\.com)/([A-Za-z0-9_]+)/status', link, re.IGNORECASE)
    if quick_match and quick_match.group(1).lower() not in ['i', 'any']:
        return quick_match.group(1).lower()

    # 3. CRITICAL FALLBACK: Use Status ID if Rate Limited
    # This stores the ID (e.g., "2019398487834783921") as the "username"
    # This prevents fraud flags because every post has a unique ID.
    return f"id_{status_id}"

# === LOGGING SETUP (MOVED TO TOP) ===
# Setup logging first so we can log errors during config
logging.basicConfig(
    level=logging.INFO,
    format='%(asctime)s - %(name)s - %(levelname)s - %(message)s',
    handlers=[
        logging.StreamHandler() # Only log to console
    ]
)
logger = logging.getLogger(__name__)


# --- REQUIRED VARS ---
try:
    # ⚠️ This is now loaded from your .env file
    OWNER_ID = int(os.getenv("OWNER_ID"))
except (ValueError, TypeError):
    logger.critical("FATAL: OWNER_ID is not set or is not a valid integer in your .env file.")
    sys.exit("Error: OWNER_ID not configured correctly in .env file.")

# --- OPTIONAL VARS ---

# ⚠️ This is now loaded from your .env file
exclude_str = os.getenv("EXCLUDE_IDS", "") # Default to empty string if not set
# Split by comma, strip whitespace, and filter out empty strings
exclude_list = [id.strip() for id in exclude_str.split(',') if id.strip()]

UNSAFE_EXCLUDE_IDS = {
    *exclude_list,    # Unpack the list
    str(OWNER_ID)      # Automatically excludes the owner
}

# ⚠️ This is now loaded from your .env file
DEFAULT_OPEN_GIF_FILE_ID = os.getenv("DEFAULT_OPEN_GIF_FILE_ID", None)

# 💡 Default Close GIF File ID
DEFAULT_CLOSE_GIF_FILE_ID = os.getenv("DEFAULT_CLOSE_GIF_FILE_ID", DEFAULT_OPEN_GIF_FILE_ID)

# ⚠️ This is now loaded from your .env file
DEFAULT_TRACKING_LINK = os.getenv("DEFAULT_TRACKING_LINK", "x.com/your_default_username")

LIST_CHUNK_SIZE = 100 # Max users per list message

# === DYNAMIC BOT CONFIGURATION (Loaded from .env) ===
# This logic dynamically builds the BOT_CONFIGS list based on your .env file
BOT_CONFIGS = []
bot_index = 1
while True:
    token = os.getenv(f"BOT_{bot_index}_TOKEN")
    name = os.getenv(f"BOT_{bot_index}_NAME")
    db_file = os.getenv(f"BOT_{bot_index}_DB_FILE")

    # Stop if the token for the next bot isn't found
    if not token:
        if bot_index == 1:
            logger.info("No bot configurations found. (Did not find BOT_1_TOKEN).")
        else:
            logger.info(f"Stopping bot config search. Did not find BOT_{bot_index}_TOKEN.")
        break

    # Check for invalid/placeholder tokens
    if "YOUR_BOT_" in token or len(token) < 10:
        logger.warning(f"Skipping BOT_{bot_index}: Token is a placeholder or invalid.")
        bot_index += 1
        continue

    # Use defaults if name or db_file are missing
    if not name:
        name = f"Bot_{bot_index}"
        logger.warning(f"BOT_{bot_index}_NAME not found, defaulting to '{name}'.")

    if not db_file:
        db_file = f"group_data_{name.lower().replace(' ', '_')}.db"
        logger.warning(f"BOT_{bot_index}_DB_FILE not found, defaulting to '{db_file}'.")

    # Add the valid bot config to the list
    BOT_CONFIGS.append({
        "name": name,
        "token": token,
        "db_file": db_file
    })
    logger.info(f"Loaded configuration for {name}.")
    bot_index += 1

if not BOT_CONFIGS:
    logger.critical("FATAL: No valid bot configurations were loaded from the .env file.")
    logger.critical("Please add at least BOT_1_TOKEN to your .env file.")
    sys.exit("Error: No valid bot configurations found in .env file.")


# === ⏰ AUTOMATED SESSION SCHEDULER CONFIGURATION ⏰ ===
# (This config is not a secret, so it can stay here)
SCHEDULED_CHATS = {
    # --- Group 1 (This group will have 3 sessions per day) ---
    -1002992139767: {
        "times": ["08:50:00", "12:18:00", "19:00:00"],
        "timezone": "Asia/Kolkata"
    },
    # --- Group 2 (This group will have only 2 sessions per day) ---
      -1002373178666: {
        "times": ["09:20:00", "13:50:00", "18:20:00"],
        "timezone": "Asia/Kolkata"
    }
}


# --- CONTEXT-AWARE DATABASE HELPERS ---
# These functions retrieve the correct DB connection/cursor/state for the currently running bot instance.
def get_db_cursor(context: ContextTypes.DEFAULT_TYPE):
    """Retrieves the cursor for the bot's specific database connection."""
    return context.application.bot_data['db_cursor']

def get_db_connection(context: ContextTypes.DEFAULT_TYPE):
    """Retrieves the connection object for the bot's specific database."""
    return context.application.bot_data['db_conn']

def get_session_phases(context: ContextTypes.DEFAULT_TYPE):
    """Retrieves the in-memory session phases dict for this bot."""
    return context.application.bot_data['session_phases']


# === DATABASE SETUP (Modified to accept a file name) ===
def setup_database(db_file):
    """Initializes the SQLite database with all required tables for bot operations."""
    # CRITICAL: check_same_thread=False is needed for multiprocessing/multithreading access
    conn = sqlite3.connect(db_file, timeout=10, check_same_thread=False)
    c = conn.cursor()

    # 1. Group Data & Links
    c.execute("""CREATE TABLE IF NOT EXISTS group_connections (
        chat_id INTEGER PRIMARY KEY, target_chat_id INTEGER NOT NULL)""")

    c.execute("""CREATE TABLE IF NOT EXISTS group_settings (
        chat_id INTEGER PRIMARY KEY, tracking_link TEXT NOT NULL)""")

    c.execute("""CREATE TABLE IF NOT EXISTS links (
        id INTEGER PRIMARY KEY AUTOINCREMENT, chat_id INTEGER NOT NULL, telegram_user TEXT,
        telegram_name TEXT, telegram_username TEXT, twitter_user TEXT, full_link TEXT,
        timestamp DATETIME DEFAULT CURRENT_TIMESTAMP)""")

    # 2. Session Status & User Lists
    c.execute("""CREATE TABLE IF NOT EXISTS status (
        chat_id INTEGER NOT NULL, telegram_user TEXT NOT NULL, completed INTEGER DEFAULT 0,
        last_done DATETIME, PRIMARY KEY (chat_id, telegram_user))""")

    c.execute("""CREATE TABLE IF NOT EXISTS srlist (
        chat_id INTEGER NOT NULL, telegram_user TEXT NOT NULL, telegram_name TEXT,
        added_on DATETIME DEFAULT CURRENT_TIMESTAMP, PRIMARY KEY (chat_id, telegram_user))""")

    c.execute("""CREATE TABLE IF NOT EXISTS safe_list (
        telegram_user TEXT PRIMARY KEY, telegram_name TEXT,
        added_on DATETIME DEFAULT CURRENT_TIMESTAMP)""")

    # 3. Session State & Custom Media
    c.execute("""CREATE TABLE IF NOT EXISTS session_state (
        chat_id INTEGER PRIMARY KEY, phase TEXT NOT NULL)""")

    c.execute("""CREATE TABLE IF NOT EXISTS automated_chats (
        chat_id INTEGER PRIMARY KEY)""")

    c.execute("""CREATE TABLE IF NOT EXISTS group_gifs (
        chat_id INTEGER PRIMARY KEY, open_gif_file_id TEXT, close_gif_file_id TEXT)""")

    # 4. Prohibited X Usernames (/p command)
    c.execute("""CREATE TABLE IF NOT EXISTS prohibited_x (
        twitter_user TEXT PRIMARY KEY, added_by INTEGER,
        added_on DATETIME DEFAULT CURRENT_TIMESTAMP)""")

    # 5. NEW: Persistent Moderation (Mutes/Bans)
    # Action can be 'mute' or 'ban'. until_date is a Unix timestamp.
    c.execute("""CREATE TABLE IF NOT EXISTS moderation (
        user_id TEXT PRIMARY KEY, action TEXT, until_date INTEGER)""")

    # 6. NEW: Dynamic Scheduling (/time command)
    c.execute("""CREATE TABLE IF NOT EXISTS group_schedules (
        chat_id INTEGER, session_label TEXT, session_time TEXT,
        PRIMARY KEY (chat_id, session_label))""")

    # 7. NEW: Rules and Custom Response Commands (/rules and /x1.../xn)
    c.execute("""CREATE TABLE IF NOT EXISTS chat_rules (
        chat_id INTEGER PRIMARY KEY, rules TEXT)""")

    c.execute("""CREATE TABLE IF NOT EXISTS custom_commands (
        chat_id INTEGER, cmd TEXT, content TEXT,
        PRIMARY KEY (chat_id, cmd))""")
    # Add this inside your setup_database function
    c.execute("""CREATE TABLE IF NOT EXISTS user_history (
    telegram_id TEXT PRIMARY KEY,
    username TEXT,
    full_name TEXT,
    last_seen DATETIME DEFAULT CURRENT_TIMESTAMP)""")

    conn.commit()
    return conn, c 

# === REGEX & HELPERS (Updated to use Context) ===
twitter_regex = re.compile(
    r"(https?://(?:www\.)?(?:twitter|x)\.com/([A-Za-z0-9_]+)/status/\d+)", re.IGNORECASE
)
username_regex = re.compile(r"@[a-zA-Z0-9_]+", re.IGNORECASE)
done_regex = re.compile(r"\b(done|completed|ad|all done|dn)\b", re.IGNORECASE)

async def is_bot_authorized_in_chat(chat: Chat) -> tuple[bool, str]:
    try:
        owner_member = await chat.get_member(OWNER_ID)
        if owner_member.status in ['left', 'kicked']:
            return (False, "OWNER_NOT_MEMBER")
    except BadRequest:
        return (False, "OWNER_NOT_MEMBER")
    return (True, "AUTHORIZED")

def get_effective_chat_id(chat_id, context: ContextTypes.DEFAULT_TYPE):
    c = get_db_cursor(context)
    c.execute("SELECT target_chat_id FROM group_connections WHERE chat_id = ?", (chat_id,))
    row = c.fetchone()
    return row[0] if row else chat_id

def tg_mention(name, user_id):
    name = name.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    return f"<a href='tg://user?id={int(user_id)}'>{name}</a>"

def get_main_link(chat_id, telegram_user, context: ContextTypes.DEFAULT_TYPE):
    c = get_db_cursor(context)
    c.execute("""SELECT twitter_user, full_link FROM links WHERE chat_id = ? AND telegram_user = ? ORDER BY id DESC LIMIT 1""", (chat_id, telegram_user,))
    return c.fetchone() or None

async def delete_message_job(context: ContextTypes.DEFAULT_TYPE):
    job_data = context.job.data
    try:
        await context.bot.delete_message(chat_id=job_data['chat_id'], message_id=job_data['message_id'])
    except BadRequest:
        pass

def to_sans_serif_monospace(text: str) -> str:
    sans_serif_map = {
        'A': '𝙰', 'B': '𝙱', 'C': '𝙲', 'D': '𝙳', 'E': '𝙴', 'F': '𝙵', 'G': '𝙶', 'H': '𝙷', 'I': '𝙸', 'J': '𝙹', 'K': '𝙺', 'L': '𝙻', 'M': '𝙼',
        'N': '𝙽', 'O': '𝙾', 'P': '𝙿', 'Q': '𝚀', 'R': '𝚁', 'S': '𝚂', 'T': '𝚃', 'U': '𝚄', 'V': '𝚅', 'W': '𝚆', 'X': '𝚇', 'Y': '𝚈', 'Z': '𝚉',
        '0': '𝟶', '1': '𝟷', '2': '𝟸', '3': '𝟹', '4': '𝟺', '5': '𝟻', '6': '𝟼', '7': '𝟽', '8': '𝟾', '9': '𝟿', ' ': ' '
    }
    return "".join(sans_serif_map.get(char, char) for char in text.upper())

async def _get_admin_mentions(chat_id: int, context: ContextTypes.DEFAULT_TYPE) -> str:
    # NOTE: This is for mentioning admins, not for exclusion logic, but kept for reference
    try:
        admins = await context.bot.get_chat_administrators(chat_id)
        mentions = [tg_mention(admin.user.full_name, admin.user.id) for admin in admins if not admin.user.is_bot]
        return " ".join(mentions)
    except Exception as e:
        logger.error(f"Could not get admin list for chat {chat_id}: {e}")
        return ""

def _get_permanent_safe_users(context: ContextTypes.DEFAULT_TYPE) -> set[str]:
    """Retrieves all user IDs from the permanent safe_list table."""
    c = get_db_cursor(context)
    c.execute("SELECT telegram_user FROM safe_list")
    return {u[0] for u in c.fetchall()}

# === PERMISSION HELPERS (Updated with all requested restrictions) ===
async def set_text_only_permissions(chat: Chat):
    permissions = ChatPermissions(
        can_send_messages=True,
        can_add_web_page_previews=False,    # <-- Disabled previews
        can_send_audios=False,
        can_send_documents=False,
        can_send_photos=False,
        can_send_videos=False,
        can_send_video_notes=False,
        can_send_voice_notes=False,
        can_send_polls=False,
        can_send_other_messages=False,
        can_change_info=False,
        can_invite_users=False, # <-- Disabled 'Add User'
        can_pin_messages=False
    )
    await chat.set_permissions(permissions)
    logger.info(f"Set permissions to TEXT-ONLY (No Previews, No Invites) for chat {chat.id}")

async def set_tracking_phase_permissions(chat: Chat):
    permissions = ChatPermissions(
        can_send_messages=True,
        can_add_web_page_previews=False,    # <-- Disabled previews
        can_send_videos=True,               # <-- ALLOWED: Video
        can_send_other_messages=True,       # <-- ALLOWED: Stickers and GIFs/Animations
        can_send_audios=False,             # <-- DENIED: Music/Audio
        can_send_documents=False,          # <-- DENIED: Files/Documents
        can_send_photos=False,             # <-- DENIED: Photos
        can_send_video_notes=False,        # <-- DENIED: Video Messages
        can_send_voice_notes=False,        # <-- DENIED: Voice Messages
        can_send_polls=False,
        can_change_info=False,
        can_invite_users=False, # <-- Disabled 'Add User'
        can_pin_messages=False
    )
    await chat.set_permissions(permissions)
    logger.info(f"Set permissions to TRACKING (Text, Video, GIF, No Previews, No Invites) for chat {chat.id}")

async def set_video_only_tracking_permissions(chat: Chat):
    permissions = ChatPermissions(
        can_send_messages=False,
        can_add_web_page_previews=False,
        can_send_videos=True,               # ALLOWED: Video
        can_send_other_messages=False,      # DENIED: No Stickers/GIFs
        can_send_audios=False,
        can_send_documents=False,
        can_send_photos=False,
        can_send_video_notes=False,
        can_send_voice_notes=False,
        can_send_polls=False,
        can_change_info=False,
        can_invite_users=False,
        can_pin_messages=False
    )
    await chat.set_permissions(permissions)
    logger.info(f"Set permissions to VIDEO-ONLY TRACKING for chat {chat.id}")
async def disable_chat(chat: Chat):
    permissions = ChatPermissions(
        can_send_messages=False, can_send_audios=False, can_send_documents=False, can_send_photos=False,
        can_send_videos=False, can_send_video_notes=False, can_send_voice_notes=False,
        can_send_polls=False, can_send_other_messages=False, can_add_web_page_previews=False,
        can_change_info=False, can_invite_users=False, can_pin_messages=False )
    await chat.set_permissions(permissions)
    logger.info(f"Disabled all member permissions for chat {chat.id}")

async def delete_triggering_command(update: Update):
    """Deletes the message that triggered the command if bot has permissions."""
    if update and update.message:
        try:
            await update.message.delete()
        except Exception:
            pass # Fails silently if bot isn't admin or message already gone

# === REFACTORED SESSION LOGIC (Updated to use Context) ===
async def _run_open_session(chat_id: int, context: ContextTypes.DEFAULT_TYPE, update: Update = None):
    session_phases = get_session_phases(context)
    c = get_db_cursor(context)
    conn = get_db_connection(context)

    # 1. DELETE THE COMMAND IMMEDIATELY
    await delete_triggering_command(update)

    # 2. GUARD: Check if already open
    if session_phases.get(chat_id) == "links":
        if update:
            # Send a temporary alert instead of the full GIF/Title sequence
            msg = await update.effective_chat.send_message("⚠️ A session is already [OPEN].")
            context.job_queue.run_once(delete_message_job, 5, data={'chat_id': chat_id, 'message_id': msg.message_id})
        return

    session_phases[chat_id] = "links"
    c.execute("INSERT OR REPLACE INTO session_state (chat_id, phase) VALUES (?, ?)", (chat_id, "links"))
    conn.commit()

    chat = await context.bot.get_chat(chat_id)
    await set_text_only_permissions(chat)
    
    # Update Title
    if "[OPEN]" not in chat.title:
        new_title = chat.title.replace("[CLOSED]", "").strip() + " [OPEN]"
        try: await chat.set_title(new_title)
        except BadRequest as e: logger.warning(f"Title error: {e}")

    # Send Open Media
    c.execute("SELECT open_gif_file_id FROM group_gifs WHERE chat_id = ?", (chat_id,))
    row = c.fetchone()
    gif_to_send = row[0] if row and row[0] else DEFAULT_OPEN_GIF_FILE_ID

    try:
        await context.bot.send_animation(chat_id, animation=gif_to_send)
    except Exception:
        await context.bot.send_message(chat_id, text="🚀 Session is now OPEN!")

    message_text = "<b> start dropping your post </b>"
    sent_message = await context.bot.send_message(chat_id=chat_id, text=message_text, parse_mode=ParseMode.HTML)
    try:
        await context.bot.pin_chat_message(chat_id=chat_id, message_id=sent_message.message_id)
    except: pass 

async def _run_tracking(chat_id: int, context: ContextTypes.DEFAULT_TYPE):
    session_phases = get_session_phases(context)
    c = get_db_cursor(context)
    conn = get_db_connection(context)

    session_phases[chat_id] = "done"
    c.execute("INSERT OR REPLACE INTO session_state (chat_id, phase) VALUES (?, ?)", (chat_id, "done"))
    conn.commit()

    chat = await context.bot.get_chat(chat_id)
    await set_tracking_phase_permissions(chat)

    # Title management
    if "[OPEN]" in chat.title:
        try: await chat.set_title(chat.title.replace("[OPEN]", "[CLOSED]"))
        except BadRequest as e: logger.warning(f"Could not set title for {chat_id}: {e}")
    elif "[CLOSED]" not in chat.title:
        try: await chat.set_title(chat.title.strip() + " [CLOSED]")
        except BadRequest as e: logger.warning(f"Could not set title for {chat_id}: {e}")

    # Calculate Deadline
    deadline_str = ""
    try:
        ist_tz = pytz.timezone("Asia/Kolkata")
        deadline_time = datetime.now(ist_tz) + timedelta(hours=1)
        deadline_str = f"\n\n⚠️ DEADLINE: {deadline_time.strftime('%I:%M %p %Z')}"
    except Exception as e:
        logger.error(f"Deadline error: {e}")

    c.execute("SELECT tracking_link, tracking_content FROM group_settings WHERE chat_id = ?", (chat_id,))
    row = c.fetchone()

    tracking_link = row[0] if row and row[0] else DEFAULT_TRACKING_LINK
    custom_content = row[1] if row and row[1] else "Like all posts of the TL account and\nDrop 'done' (or 'ad', 'completed') to be marked safe ✅"

    message_text = f"Timeline Updated 👇\n\n{tracking_link}\n\n{custom_content}{deadline_str}"

    try:
        sent_message = await context.bot.send_message(chat_id=chat_id, text=message_text, disable_web_page_preview=True)
        await context.bot.pin_chat_message(chat_id=chat_id, message_id=sent_message.message_id)
    except BadRequest as e:
        logger.error(f"Error starting tracking: {e}")

    # Automation check
    c.execute("SELECT 1 FROM automated_chats WHERE chat_id = ?", (chat_id,))
    if c.fetchone():
        job_queue = context.job_queue
        job_queue.run_once(_send_unsafe_list_job, 30 * 60, data={'chat_id': chat_id}, name=f"unsafe_{chat_id}_1")
        job_queue.run_once(_send_unsafe_list_job, 40 * 60, data={'chat_id': chat_id}, name=f"unsafe_{chat_id}_2")
        job_queue.run_once(_send_unsafe_list_job, 45 * 60, data={'chat_id': chat_id}, name=f"unsafe_{chat_id}_3")

 
async def _run_muteall(chat_id: int, context: ContextTypes.DEFAULT_TYPE, duration_days: int, is_automated: bool = False, update: Update = None):
    """
    Mutes all users who have not completed their tasks.
    Replies to the command if manual, or sends a message if automated.
    """
    c = get_db_cursor(context)
    # 1. Calculate mute duration (Until Date)
    until_timestamp = int((datetime.utcnow() + timedelta(days=duration_days)).timestamp())
    
    # 2. Get User Sets from Database
    c.execute("SELECT DISTINCT telegram_user FROM links WHERE chat_id = ?", (chat_id,))
    all_users = {u[0] for u in c.fetchall()}
    
    c.execute("SELECT telegram_user FROM status WHERE chat_id = ? AND completed=1", (chat_id,))
    completed = {u[0] for u in c.fetchall()}
    
    c.execute("SELECT telegram_user FROM srlist WHERE chat_id = ?", (chat_id,))
    sr_users = {u[0] for u in c.fetchall()}

    # 3. Get Exclusion List (Admins, Owner, and Permanent Safe List)
    admin_users = set()
    try:
        admins = await context.bot.get_chat_administrators(chat_id)
        admin_users = {str(admin.user.id) for admin in admins if not admin.user.is_bot}
    except Exception as e:
        logger.warning(f"Could not fetch admin list for chat {chat_id}: {e}")

    safe_users = _get_permanent_safe_users(context) 

    # 4. Calculate final list to mute
    # (All who posted) - (Completed) - (Excludes) - (Admins) - (Permanent Safe)
    unsafe_users = all_users - completed
    final_to_mute = (unsafe_users.union(sr_users)) - UNSAFE_EXCLUDE_IDS - admin_users - safe_users

    if not final_to_mute:
        if update and update.message:
            await update.message.reply_text("✅ Check complete. No unsafe users found to mute.")
        return

    # 5. Mute Execution
    chat = await context.bot.get_chat(chat_id)
    muted_names = []
    
    for tg_user in final_to_mute:
        try:
            # Applying the restriction
            await chat.restrict_member(
                int(tg_user), 
                ChatPermissions(can_send_messages=False), 
                until_date=until_timestamp
            )
            
            # Use 'full_name' column as per your user_history table schema
            c.execute("SELECT full_name FROM user_history WHERE telegram_id = ?", (tg_user,))
            row = c.fetchone()
            name = row[0] if row else f"ID: {tg_user}"
            muted_names.append(tg_mention(name, tg_user))
        except Exception as e:
            logger.warning(f"Failed to mute user {tg_user}: {e}")

    # 6. Send Formatted Report
    if muted_names:
        header_text = to_sans_serif_monospace("MUTE COMPLETE")
        msg = f"🔇 {header_text}\n"
        msg += f"ᴅᴜʀᴀᴛɪᴏɴ: {duration_days} ᴅᴀʏs\n\n"
        msg += f"🚫 Muted Users ({len(muted_names)}):\n"
        msg += "\n".join(muted_names)
        
        # Pull the tracking link for the footer
        c.execute("SELECT tracking_link FROM group_settings WHERE chat_id = ?", (chat_id,))
        row = c.fetchone()
        tl_link = row[0] if row and row[0] else DEFAULT_TRACKING_LINK
        msg += f"\n\nTL ɪᴅ : {tl_link}"
        
        # Disable link preview using the modern LinkPreviewOptions
        preview_options = LinkPreviewOptions(is_disabled=True)

        if update and update.message:
            # Reply to the /muteall command
            await update.message.reply_text(
                text=msg, 
                parse_mode=ParseMode.HTML, 
                link_preview_options=preview_options
            )
        else:
            # Send as a new message (for automated transitions)
            await context.bot.send_message(
                chat_id=chat_id, 
                text=msg, 
                parse_mode=ParseMode.HTML, 
                link_preview_options=preview_options
            )  

     
async def _run_close_session(chat_id: int, context: ContextTypes.DEFAULT_TYPE, update: Update = None):
    # 1. DELETE THE TRIGGERING COMMAND
    await delete_triggering_command(update)

    session_phases = get_session_phases(context)
    c = get_db_cursor(context)
    conn = get_db_connection(context)

    if chat_id in session_phases:
        del session_phases[chat_id]

    c.execute("DELETE FROM session_state WHERE chat_id = ?", (chat_id,))

    # Clear job queue for this chat
    job_queue = context.job_queue
    for prefix in ["reminder_", "unsafe_"]:
        jobs = job_queue.get_jobs_by_name(f"{prefix}{chat_id}")
        for job in jobs:
            job.schedule_removal()

    # Clear session data
    c.execute("DELETE FROM links WHERE chat_id = ?", (chat_id,))
    c.execute("DELETE FROM status WHERE chat_id = ?", (chat_id,))
    c.execute("DELETE FROM srlist WHERE chat_id = ?", (chat_id,))
    conn.commit()

    chat = await context.bot.get_chat(chat_id)
    await disable_chat(chat)
    
    new_title = chat.title.replace("[OPEN]", "").replace("[CLOSED]", "").strip() + " [CLOSED]"
    try: await chat.set_title(new_title)
    except: pass

    # 2. SEND MESSAGE AND DO NOT DELETE IT
    # We use send_message because the original command is deleted (no reply)
    await context.bot.send_message(chat_id=chat_id, text="🗑️ Previous session closed. All data cleared!")

    logger.info(f"Successfully closed session for chat {chat_id}")
 

# === AUTOMATED JOBS (Updated to use Context) ===
async def _send_reminder_job(context: ContextTypes.DEFAULT_TYPE):
    chat_id = context.job.data['chat_id']
    text = context.job.data['text']

    if get_session_phases(context).get(chat_id) != "links":
        logger.warning(f"Reminder job for chat {chat_id} skipped, session not in 'links' phase.")
        return

    full_text = text
    if "Last 10 mins" in text:
        admin_mentions = await _get_admin_mentions(chat_id, context)
        if admin_mentions:
            full_text += f"\n\n{admin_mentions}"

    try:
        # Prevents link preview for reminder messages
        sent_message = await context.bot.send_message(chat_id=chat_id, text=full_text, parse_mode=ParseMode.HTML, disable_web_page_preview=True)
        await context.bot.pin_chat_message(chat_id=chat_id, message_id=sent_message.message_id)
        logger.info(f"Sent and pinned reminder '{text}' in chat {chat_id}")
    except Exception as e:
        logger.error(f"Failed to send/pin reminder in chat {chat_id}: {e}")

async def run_automated_session(context: ContextTypes.DEFAULT_TYPE):
    chat_id = context.job.data['chat_id']
    logger.info(f"Starting automated session transition for chat_id: {chat_id}")
    c = get_db_cursor(context)

    try:
        # --- 1. Closing sequence for the PREVIOUS session ---
        await _send_unsafe_list_job(context, chat_id=chat_id)

        logger.info(f"Waiting 10 minutes before muting for chat {chat_id}")
        await asyncio.sleep(10 * 60)

        await _run_muteall(chat_id, context, duration_days=2, is_automated=True)
        await asyncio.sleep(5)
        await _run_close_session(chat_id, context)
        await asyncio.sleep(5)

        # --- 2. Opening sequence for the NEW session ---
        await _run_open_session(chat_id, context)

        # --- 3. Schedule reminders for the NEW session if automation is enabled ---
        c.execute("SELECT 1 FROM automated_chats WHERE chat_id = ?", (chat_id,))
        if c.fetchone():
            job_queue = context.job_queue
            job_data = {"chat_id": chat_id}
            job_queue.run_once(_send_reminder_job, 45 * 60, data={**job_data, "text": "keep dropping links🔗"}, name=f"reminder_45_{chat_id}")
            job_queue.run_once(_send_reminder_job, 90 * 60, data={**job_data, "text": "keep dropping links🔗"}, name=f"reminder_90_{chat_id}")
            job_queue.run_once(_send_reminder_job, 120 * 60, data={**job_data, "text": "⚠️ Last 10 mins"}, name=f"reminder_120_{chat_id}")

            # Also schedule the closing warnings
            job_queue.run_once(_send_unsafe_list_job, 30 * 60, data={'chat_id': chat_id}, name=f"unsafe_{chat_id}_1")
            job_queue.run_once(_send_unsafe_list_job, 40 * 60, data={'chat_id': chat_id}, name=f"unsafe_{chat_id}_2")
            job_queue.run_once(_send_unsafe_list_job, 45 * 60, data={'chat_id': chat_id}, name=f"unsafe_{chat_id}_3")
            logger.info(f"Scheduled automated reminders for chat {chat_id}")

    except Exception as e:
        logger.error(f"A critical error occurred during automated session transition for {chat_id}: {e}")
        logger.error(traceback.format_exc())
        await context.bot.send_message(chat_id=chat_id, text=f"🚨 A critical error occurred in automation. Please check logs.")
    logger.info(f"Automated session transition finished for chat_id: {chat_id}")


# === AUTHORIZATION DECORATORS (Unchanged) ===
def owner_only(func):
    """Restricts the use of a command to the bot owner."""
    @wraps(func)
    async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE, *args, **kwargs):
        if not update.effective_user:
            return
        if update.effective_user.id != OWNER_ID:
            await update.message.reply_text("⚠️ This command can only be used by the bot owner.")
            return
        return await func(update, context, *args, **kwargs)
    return wrapper

def bot_is_authorized(func):
    """Restricts the use of a command to admins, owners, and anonymous admins."""
    @wraps(func)
    async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE, *args, **kwargs):
        # 1. CRITICAL GATEKEEPER: If it's a reaction or not a message, ignore it.
        if not update.message:
            return

        if not update.effective_chat: 
            return
        
        user = update.effective_user
        chat = update.effective_chat
        
        # 1. Check if bot is authorized in this chat (owner logic)
        is_authorized, reason = await is_bot_authorized_in_chat(chat)
        if not is_authorized:
            if reason == "OWNER_NOT_MEMBER": 
                await update.message.reply_text("Bot deactivated: owner not in group.")
            return

        # 2. Authorization Logic
        # Case A: Bot Owner
        if user and user.id == OWNER_ID:
            return await func(update, context, *args, **kwargs)

        # Case B: Anonymous Admin (Posted as the Group itself)
        # In Telegram, Anonymous Admins have a specific ID or no user object in some updates
        if update.message and update.message.sender_chat and update.message.sender_chat.id == chat.id:
            logger.info(f"Command '{update.message.text}' accepted from Anonymous Admin in {chat.id}")
            return await func(update, context, *args, **kwargs)

        # Case C: Regular Admin
        if user:
            try:
                member = await chat.get_member(user.id)
                if member.status in [ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER]:
                    return await func(update, context, *args, **kwargs)
                else:
                    # Optional: Don't reply to save 'cleaning' effort, or delete the warning
                    msg = await update.message.reply_text("⚠️ Only group admins can use this command.")
                    context.job_queue.run_once(delete_message_job, 5, data={'chat_id': chat.id, 'message_id': msg.message_id})
                    return
            except BadRequest:
                return
                
        return
    return wrapper
 
def get_moderation_target(update: Update, context: ContextTypes.DEFAULT_TYPE) -> tuple[str, str, int]:
    """
    Retrieves user data. If no username exists, it falls back to the User ID.
    Returns: (user_id_str, display_name, effective_chat_id)
    """
    if not update or not update.message:
        return None, None, update.effective_chat.id if update.effective_chat else None

    c = get_db_cursor(context)
    current_chat_id = update.effective_chat.id
    effective_chat_id = get_effective_chat_id(current_chat_id, context)

    # 1. Handle Reply (Best way to get ID and Name)
    if update.message.reply_to_message:
        target = update.message.reply_to_message.from_user
        return str(target.id), target.full_name, effective_chat_id

    # 2. Handle Arguments (@username or numeric ID)
    if context.args:
        target = context.args[0]
        if target.startswith('@'):
            username = target.replace('@', '').lower()
            # Search database for the ID associated with this username
            c.execute("SELECT telegram_id, full_name FROM user_history WHERE username = ?", (username,))
            row = c.fetchone()
            if row:
                return str(row[0]), row[1], effective_chat_id
        else:
            try:
                # If they provided a raw ID
                user_id = str(int(target))
                c.execute("SELECT full_name FROM user_history WHERE telegram_id = ?", (user_id,))
                row = c.fetchone()
                return user_id, (row[0] if row else "User"), effective_chat_id
            except ValueError: pass

    return None, None, effective_chat_id      
# === COMMAND HANDLERS & OTHER FUNCTIONS (Updated to use Context) ===

async def handle_chat_member_update(update: Update, context: ContextTypes.DEFAULT_TYPE) -> None:
    if not update.chat_member: return
    if update.chat_member.new_chat_member.user.id == OWNER_ID:
        chat_id = update.effective_chat.id
        if update.chat_member.new_chat_member.status in [ChatMemberStatus.LEFT, ChatMemberStatus.KICKED]:
            await context.bot.send_message(chat_id, "Bot owner has left. Bot deactivated in this chat.")
            logger.info(f"Bot ops ceased in chat {chat_id} because owner left.")

@bot_is_authorized
async def open_session(update: Update, context: ContextTypes.DEFAULT_TYPE):
    # Pass 'update' so it can delete the /open command
    await _run_open_session(get_effective_chat_id(update.effective_chat.id, context), context, update=update)
@bot_is_authorized
async def prohibit_x(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("Usage: /p @username")
        return
    x_user = context.args[0].replace('@', '').lower()
    c, conn = get_db_cursor(context), get_db_connection(context)
    c.execute("INSERT OR REPLACE INTO prohibited_x (twitter_user, added_by) VALUES (?, ?)", (x_user, update.effective_user.id))
    conn.commit()
    await update.message.reply_text(f"✅ X ID @{x_user} has been added to the prohibited list.")

@bot_is_authorized
async def unprohibit_x(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("Usage: /up @username")
        return
    x_user = context.args[0].replace('@', '').lower()
    c, conn = get_db_cursor(context), get_db_connection(context)
    c.execute("DELETE FROM prohibited_x WHERE twitter_user = ?", (x_user,))
    conn.commit()
    await update.message.reply_text(f"🗑️ X ID @{x_user} removed from prohibited list.")

async def _get_user_info_from_args_or_reply(update: Update, context: ContextTypes.DEFAULT_TYPE) -> tuple[str, str, bool]:
    """Retrieves user ID and name from reply or @username argument. Returns (user_id, name, success_flag)."""
    user_id = None
    name = None

    # 1. Check reply
    if update.message.reply_to_message:
        target_user = update.message.reply_to_message.from_user
        user_id = str(target_user.id)
        name = target_user.full_name

    # 2. Check arguments for Telegram ID
    elif context.args:
        arg = context.args[0].strip()
        if arg.startswith('@'):
            # For permanent saving, reliable ID is preferred. We can't resolve @username to ID here easily.
            await update.message.reply_text("⚠️ Cannot reliably save users by username (@). Please reply to their message or provide their numeric Telegram ID.")
            return None, None, False
        try:
            user_id = str(int(arg))
            # Try to fetch name if possible, otherwise use a generic name
            try:
                user = await context.bot.get_chat_member(update.effective_chat.id, int(user_id))
                name = user.user.full_name
            except Exception:
                name = f"ID: {user_id}"
        except ValueError:
            await update.message.reply_text("⚠️ Invalid format. Please reply to a message or provide a numeric Telegram ID.")
            return None, None, False

    if user_id is None:
        await update.message.reply_text("⚠️ Usage: Reply to a user's message, or use /command <Telegram ID>.")
        return None, None, False

    return user_id, name, True

@owner_only
async def save_user(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Adds a user to the permanent safe list."""
    user_id, name, success = await _get_user_info_from_args_or_reply(update, context)
    if not success:
        return

    if user_id == str(OWNER_ID):
        await update.message.reply_text("ℹ️ The bot owner is safe.")
        return

    c = get_db_cursor(context)
    conn = get_db_connection(context)

    try:
        c.execute("INSERT OR REPLACE INTO safe_list (telegram_user, telegram_name) VALUES (?, ?)", (user_id, name))
        conn.commit()
        # Removed markdown bolding
        await update.message.reply_text(f"✅ User {tg_mention(name, user_id)} has been SAVED ", parse_mode=ParseMode.HTML)
    except Exception as e:
        logger.error(f"Error saving user {user_id}: {e}")
        await update.message.reply_text("❌ Database error when saving user.")


@owner_only
async def unsave_user(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Removes a user from the permanent safe list."""
    user_id, name, success = await _get_user_info_from_args_or_reply(update, context)
    if not success:
        return

    if user_id == str(OWNER_ID):
        await update.message.reply_text("ℹ️ The bot owner cannot be 'unsaved'.")
        return

    c = get_db_cursor(context)
    conn = get_db_connection(context)

    deleted_count = c.execute("DELETE FROM safe_list WHERE telegram_user = ?", (user_id,)).rowcount
    conn.commit()

    if deleted_count > 0:
        # Removed markdown bolding
        await update.message.reply_text(f"🗑️ User {tg_mention(name, user_id)} has been removed from the safe list.", parse_mode=ParseMode.HTML)
    else:
        # Removed markdown bolding
        await update.message.reply_text(f"ℹ️ User {tg_mention(name, user_id)} was not found in the safe list.", parse_mode=ParseMode.HTML)


@bot_is_authorized
async def startad(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Alternative to /tracking.
    Sets session phase to 'done', reminds users to type 'ad' or 'done', and updates the chat title.
    """
    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    session_phases = get_session_phases(context)
    c = get_db_cursor(context)
    conn = get_db_connection(context)

    # 1. Set the session phase to 'done'
    session_phases[effective_chat_id] = "done"
    c.execute("INSERT OR REPLACE INTO session_state (chat_id, phase) VALUES (?, ?)", (effective_chat_id, "done"))
    conn.commit()

    chat = await context.bot.get_chat(effective_chat_id)

    # 2. Change the chat title (mirroring /tracking)
    if "[OPEN]" in chat.title:
        try: await chat.set_title(chat.title.replace("[OPEN]", "[CLOSED]"))
        except BadRequest as e: logger.warning(f"Could not set title for {effective_chat_id}: {e}")
    elif "[CLOSED]" not in chat.title:
        try: await chat.set_title(chat.title.strip() + " [CLOSED]")
        except BadRequest as e: logger.warning(f"Could not set title for {effective_chat_id}: {e}")


    # 3. Set tracking phase permissions (allowing video/GIF media submissions)
    try:
        await set_tracking_phase_permissions(chat)
    except Exception as e:
        logger.error(f"Error setting tracking permissions in {effective_chat_id}: {e}")
        await update.message.reply_text("⚠️ Could not set tracking phase permissions. Please check bot admin rights.")

    # 4. Drop the specific reply message
    reply_text = "⚠️Users who shared links must now type: 'ad', 'all done', 'done' to be marked safe.✅️"

    try:
        await update.message.reply_text(reply_text)
    except BadRequest as e:
        logger.error(f"Error sending startad reply in {effective_chat_id}: {e}")

    # Note: Skipping auto-unsafe scheduling.
    logger.info(f"Successfully started 'done' phase manually via /startad for chat {effective_chat_id}")


@bot_is_authorized
async def tracking(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await delete_triggering_command(update) # Delete /tracking
    await _run_tracking(get_effective_chat_id(update.effective_chat.id, context), context)

@bot_is_authorized
async def muteall(update: Update, context: ContextTypes.DEFAULT_TYPE):
    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    duration_str = context.args[0] if context.args else "2d"
    match = re.match(r"(\d+)([dhm])", duration_str.lower())
    if match:
        value, unit = int(match.group(1)), match.group(2)
        if unit == 'd':
            # Pass the 'update' object so the helper can reply to it
            await _run_muteall(effective_chat_id, context, duration_days=value, update=update)
        else:
            await update.message.reply_text("Manual mute only supports days (e.g., /muteall 2d).")
    else:
        await update.message.reply_text("⚠️ Invalid duration format. Use 2d, 5d etc.")

@bot_is_authorized
async def close_session(update: Update, context: ContextTypes.DEFAULT_TYPE):
    # Pass the 'update' object so the helper can reply to it
    await _run_close_session(get_effective_chat_id(update.effective_chat.id, context), context, update=update)

async def _generate_unsafe_list_message(chat_id: int, context: ContextTypes.DEFAULT_TYPE) -> str:
    c = get_db_cursor(context)

    # 1. Get all users who posted links
    c.execute("SELECT DISTINCT telegram_user FROM links WHERE chat_id = ?", (chat_id,))
    all_users = {u[0] for u in c.fetchall()}

    # 2. Get users who marked 'done'
    c.execute("SELECT telegram_user FROM status WHERE chat_id = ? AND completed=1", (chat_id,))
    completed_users = {u[0] for u in c.fetchall()}

    # 3. Get Admins & Permanent Safes
    admin_users = set()
    try:
        admins = await context.bot.get_chat_administrators(chat_id)
        admin_users = {str(admin.user.id) for admin in admins if not admin.user.is_bot}
    except: pass
    
    safe_users = _get_permanent_safe_users(context)

    # 4. Calculate final Unsafe set
    unsafe_users = all_users - completed_users - UNSAFE_EXCLUDE_IDS - admin_users - safe_users

    if not unsafe_users:
        return "✅ All users are safe."

    # Header in Sans-Serif Monospace
    msg = f"{to_sans_serif_monospace('UNSAFE USERS')}\n"
    msg += "━━━━━━━━━━━━━━━\n"
    
    user_mentions = []
    for tg_user in unsafe_users:
        # Fetching from user_history using the correct column 'full_name'
        c.execute("SELECT full_name FROM user_history WHERE telegram_id = ?", (tg_user,))
        row = c.fetchone()
        name = row[0] if row else f"User {tg_user}"
        user_mentions.append(tg_mention(name, tg_user))

    msg += "\n".join(user_mentions)

    # 5. Add Footer with TL ID
    c.execute("SELECT tracking_link FROM group_settings WHERE chat_id = ?", (chat_id,))
    row = c.fetchone()
    tl_link = row[0] if row and row[0] else DEFAULT_TRACKING_LINK
    msg += f"\n\n ŦŁ ƗĐ: {tl_link}"

    return msg

async def _send_unsafe_list_job(context: ContextTypes.DEFAULT_TYPE, chat_id: int = None):
    effective_chat_id = chat_id
    if effective_chat_id is None and context.job:
        effective_chat_id = context.job.data.get('chat_id')

    if not effective_chat_id:
        return

    message_to_send = await _generate_unsafe_list_message(effective_chat_id, context)
    
    if "All users are safe" in message_to_send:
        return

    # FIX: Add link_preview_options here too!
    await context.bot.send_message(
        chat_id=effective_chat_id, 
        text=message_to_send, 
        parse_mode=ParseMode.HTML,
        link_preview_options=LinkPreviewOptions(is_disabled=True)
    )

@owner_only
async def enable_automation(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    conn = get_db_connection(context)
    c.execute("INSERT OR IGNORE INTO automated_chats (chat_id) VALUES (?)", (chat_id,))
    conn.commit()
    await update.message.reply_text("✅ All automated reminders have been ENABLED for this chat.")

@owner_only
async def disable_automation(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    conn = get_db_connection(context)
    c.execute("DELETE FROM automated_chats WHERE chat_id = ?", (chat_id,))
    conn.commit()
    await update.message.reply_text("❌ All automated reminders have been DISABLED for this chat.")

@owner_only
async def status_automation(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    c.execute("SELECT 1 FROM automated_chats WHERE chat_id = ?", (chat_id,))

    if c.fetchone():
        await update.message.reply_text("ℹ️ Automated reminders are currently ENABLED.")
    else:
        await update.message.reply_text("ℹ️ Automated reminders are currently DISABLED.")

@bot_is_authorized
async def set_open_gif(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Sets a custom opening GIF for the group by replying to a GIF."""
    if not update.message.reply_to_message or not update.message.reply_to_message.animation:
        await update.message.reply_text("⚠️ Please use this command by replying to a GIF.")
        return

    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    new_gif_id = update.message.reply_to_message.animation.file_id

    c = get_db_cursor(context)
    conn = get_db_connection(context)

    # 1. Ensure a row exists for this chat_id
    c.execute("INSERT OR IGNORE INTO group_gifs (chat_id) VALUES (?)", (effective_chat_id,))

    # 2. Update the specific column
    c.execute("UPDATE group_gifs SET open_gif_file_id = ? WHERE chat_id = ?",
              (new_gif_id, effective_chat_id))
    conn.commit()

    logger.info(f"Custom open GIF set for chat {effective_chat_id}")
    await update.message.reply_animation(
        animation=new_gif_id,
        caption="✅ New open session GIF has been set for this group."
    )

@bot_is_authorized
async def set_close_gif(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Sets a custom closing GIF/Media for the group by replying to a Media."""
    reply_to = update.message.reply_to_message

    if not reply_to:
        await update.message.reply_text("⚠️ Please use this command by replying to an **Animation (GIF), Video, Photo, or Document**.")
        return

    new_gif_id = None
    media_type = ""

    # Prioritize media file IDs
    if reply_to.animation:
        new_gif_id = reply_to.animation.file_id
        media_type = "Animation/GIF"
    elif reply_to.video:
        new_gif_id = reply_to.video.file_id
        media_type = "Video"
    elif reply_to.photo:
        # Use the largest photo size's file ID
        new_gif_id = reply_to.photo[-1].file_id
        media_type = "Photo"
    elif reply_to.document:
        new_gif_id = reply_to.document.file_id
        media_type = "Document/File"

    if not new_gif_id:
        await update.message.reply_text("⚠️ Could not find a valid media file ID in the replied message. Supported: GIF, Video, Photo, Document.")
        return

    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    conn = get_db_connection(context)

    # 1. Ensure a row exists for this chat_id
    c.execute("INSERT OR IGNORE INTO group_gifs (chat_id) VALUES (?)", (effective_chat_id,))

    # 2. Update the specific column
    c.execute("UPDATE group_gifs SET close_gif_file_id = ? WHERE chat_id = ?",
              (new_gif_id, effective_chat_id))
    conn.commit()

    logger.info(f"Custom close Media set for chat {effective_chat_id}. Type: {media_type}")

    # Send the media back for confirmation based on its type
    if reply_to.animation:
        await update.message.reply_animation(animation=new_gif_id, caption=f"✅ New close session Media ({media_type}) has been set for this group.")
    elif reply_to.video:
        await update.message.reply_video(video=new_gif_id, caption=f"✅ New close session Media ({media_type}) has been set for this group.")
    elif reply_to.photo:
        await update.message.reply_photo(photo=new_gif_id, caption=f"✅ New close session Media ({media_type}) has been set for this group.")
    elif reply_to.document:
        await update.message.reply_document(document=new_gif_id, caption=f"✅ New close session Media ({media_type}) has been set for this group.")

@bot_is_authorized
async def users(update: Update, context: ContextTypes.DEFAULT_TYPE):
    c = get_db_cursor(context)
    c.execute("SELECT COUNT(DISTINCT telegram_user) FROM links WHERE chat_id = ?", (get_effective_chat_id(update.effective_chat.id, context),))
    total_unique = c.fetchone()[0]
    await update.message.reply_text(f"📊 {to_sans_serif_monospace('Total Users:')} {total_unique}")

@bot_is_authorized
async def multiple_link(update: Update, context: ContextTypes.DEFAULT_TYPE):
    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    c.execute("SELECT telegram_user, telegram_name, twitter_user, full_link FROM links WHERE chat_id = ? ORDER BY telegram_user, id", (effective_chat_id,))
    rows = c.fetchall()
    user_links = {}
    for tg_user, tg_name, tw_user, link in rows:
        user_links.setdefault((tg_user, tg_name), []).append((tw_user, link))
    msg = f"🔗 {to_sans_serif_monospace('Multiple Links by Same User')}\n"
    msg += "━━━━━━━━━━━━━━━\n"
    count_multi = 0
    for (tg_user, tg_name), links in user_links.items():
        if len(links) > 1:
            count_multi += 1; msg += f"{count_multi}. 🙍🏻‍♂️ {tg_mention(tg_name, tg_user)}\n"
            for idx, (tw_user, link) in enumerate(links, 1): msg += f"      {idx}. 𝕏 <a href='{link}'>@{tw_user}</a>\n"
            msg += "\n"
    if count_multi == 0: msg += "✅ No user shared multiple links.\n\n"
    tw_map = {}
    for tg_user, tg_name, tw_user, link in rows: tw_map.setdefault(tw_user, []).append((tg_user, tg_name, link))
    msg += f"🚨 {to_sans_serif_monospace('Fraud (Same X by Different Users)')}\n"
    msg += "━━━━━━━━━━━━━━━\n"
    count_fraud = 0
    for tw_user, tg_list in tw_map.items():
        if len({u[0] for u in tg_list}) > 1:
            count_fraud += 1; msg += f"{count_fraud}. 𝕏 @{tw_user}\n"
            for i, (tg_user, tg_name, link) in enumerate(tg_list, 1): msg += f"      {i}. 🙍🏻‍♂️ {tg_mention(tg_name, tg_user)} → <a href='{link}'>Link</a>\n"
            msg += "\n"
    if count_fraud == 0: msg += "✅ No fraud cases found."

    # Disable link preview for the entire message
    await update.message.reply_text(
        msg,
        parse_mode=ParseMode.HTML,
        disable_web_page_preview=True
    )

@bot_is_authorized
async def list_users(update: Update, context: ContextTypes.DEFAULT_TYPE):
    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    c.execute("SELECT DISTINCT telegram_user, telegram_name FROM links WHERE chat_id = ?", (effective_chat_id,))
    all_users = c.fetchall()

    if not all_users:
        await update.message.reply_text("• No users have shared links yet.")
        return

    users_with_links = []
    for (tg_user, name) in all_users:
        main = get_main_link(effective_chat_id, tg_user, context)
        if main and main[0]:
            twitter_username = main[0]
            users_with_links.append((tg_user, name, twitter_username))

    if not users_with_links:
        await update.message.reply_text("• No users with valid links found in the current session.")
        return

    total_users = len(users_with_links)
    list_counter = 1

    # Split the users into chunks (max 100 per message)
    for i in range(0, total_users, LIST_CHUNK_SIZE):
        chunk = users_with_links[i:i + LIST_CHUNK_SIZE]

        # Build the message header
        if i == 0:
            header = f"📋 {to_sans_serif_monospace(f'USERS LIST (1-{min(LIST_CHUNK_SIZE, total_users)} of {total_users})')}\n"
        else:
            start_num = i + 1
            end_num = min(i + LIST_CHUNK_SIZE, total_users)
            header = f"📋 {to_sans_serif_monospace(f'USERS LIST ({start_num}-{end_num} of {total_users})')}\n"

        msg = header + "━━━━━━━━━━━━━━━\n"

        # Add user entries for the current chunk
        for tg_user, name, twitter_username in chunk:
            msg += f"{list_counter}. {tg_mention(name, tg_user)} : 𝕏 ɪ ᴅ @{twitter_username}\n"
            list_counter += 1

        # Send the message chunk
        await update.message.reply_text(msg, parse_mode=ParseMode.HTML)

@bot_is_authorized
async def get_links(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update or not update.message:
        return

    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    
    # 1. FORCE CHECK FOR REPLY
    replied_msg = update.message.reply_to_message
    
    if replied_msg is not None:
        # It's a reply! Focus only on this user.
        target = replied_msg.from_user
        target_id = str(target.id)

        c.execute("""SELECT twitter_user, full_link FROM links 
                     WHERE chat_id = ? AND telegram_user = ? 
                     ORDER BY id DESC LIMIT 1""", 
                  (effective_chat_id, target_id))
        
        row = c.fetchone()
        
        if row:
            msg = f"🔗 <b>Link for {tg_mention(target.full_name, target.id)}:</b>\n"
            msg += f"𝕏 <a href='{row[1]}'>@{row[0]}</a>"
        else:
            msg = f"⚠️ No link found for {tg_mention(target.full_name, target.id)} in the current session."
            
        return await update.message.reply_text(
            text=msg, 
            parse_mode=ParseMode.HTML,
            link_preview_options=LinkPreviewOptions(is_disabled=True)
        )

    # 2. NO REPLY? SHOW WHOLE LIST
    c.execute("SELECT DISTINCT telegram_user, telegram_name, twitter_user, full_link FROM links WHERE chat_id = ?", (effective_chat_id,))
    rows = c.fetchall()
    
    if not rows:
        return await update.message.reply_text("• No links found.")
        
    header = f"📋 {to_sans_serif_monospace('User Links')}\n"
    msg = header + "━━━━━━━━━━━━━━━\n"
    
    for idx, (tg_id, name, tw_user, link) in enumerate(rows, 1):
        msg += f"{idx}. {tg_mention(name, tg_id)} → <a href='{link}'>@{tw_user}</a>\n"
    
    await update.message.reply_text(
        text=msg, 
        parse_mode=ParseMode.HTML, 
        link_preview_options=LinkPreviewOptions(is_disabled=True)
    )         
@bot_is_authorized
async def clean_chat(update: Update, context: ContextTypes.DEFAULT_TYPE):
    try: count = int(context.args[0]) if context.args else 1000
    except (ValueError, IndexError): count = 1000
    chat_id = update.effective_chat.id
    command_message_id = update.message.message_id
    deleted_count = 0
    # Iterate backwards from the command message ID to delete previous messages
    for message_id in range(command_message_id, command_message_id - count - 1, -1):
        if message_id <= 0: break
        try:
            await context.bot.delete_message(chat_id=chat_id, message_id=message_id)
            deleted_count += 1
        except RetryAfter as e:
            await asyncio.sleep(e.retry_after)
            try: await context.bot.delete_message(chat_id=chat_id, message_id=message_id); deleted_count += 1
            except (BadRequest, RetryAfter): pass
        except BadRequest: pass
    confirmation_msg = await context.bot.send_message(chat_id=chat_id, text=f"✅️ Chat cleaned. {deleted_count} message(s) deleted.")
    context.job_queue.run_once(delete_message_job, 5, data={'chat_id': chat_id, 'message_id': confirmation_msg.message_id})

@bot_is_authorized
async def set_link(update: Update, context: ContextTypes.DEFAULT_TYPE):
    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    conn = get_db_connection(context)

    if not context.args:
        await update.message.reply_text("Usage: /set <link>\nExample: /set x.com/your_user")
        return

    new_link = context.args[0]

    # 1. Try to update only the tracking_link so we don't touch tracking_content
    c.execute("UPDATE group_settings SET tracking_link = ? WHERE chat_id = ?", (new_link, effective_chat_id))

    # 2. If no row was updated, it means the group isn't in the table yet, so insert it
    if c.rowcount == 0:
        c.execute("INSERT INTO group_settings (chat_id, tracking_link) VALUES (?, ?)", (effective_chat_id, new_link))

    conn.commit()

    # Escape for MarkdownV2
    escaped_link = new_link.replace('_', '\\_').replace('*', '\\*').replace('[', '\\[').replace(']', '\\]').replace('(', '\\(').replace(')', '\\)').replace('~', '\\~').replace('`', '\\`').replace('>', '\\>').replace('#', '\\#').replace('+', '\\+').replace('-', '\\-').replace('=', '\\=').replace('|', '\\|').replace('{', '\\{').replace('}', '\\}').replace('.', '\\.').replace('!', '\\!')
    await update.message.reply_text(f"✅ Tracking link set to: {escaped_link}", parse_mode="MarkdownV2")


@bot_is_authorized
async def mark_done(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.message.reply_to_message:
        await update.message.reply_text("⚠️ Please use this command by replying to a user's message.")
        return

    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    conn = get_db_connection(context)

    target_user = update.message.reply_to_message.from_user

    c.execute("INSERT OR REPLACE INTO status (chat_id, telegram_user, completed, last_done) VALUES (?, ?, 1, CURRENT_TIMESTAMP)", (effective_chat_id, str(target_user.id)))
    conn.commit()

    main = get_main_link(effective_chat_id, str(target_user.id), context)

    if main:
        # Simplified reply_text to only show the X ID link
        reply_text = f"𝕏 ɪ ᴅ :- <a href='{main[1]}'>@{main[0]}</a>"
    else:
        reply_text = f"✅️ Marked {tg_mention(target_user.full_name, target_user.id)} as done, but no link was found for them."

    await update.message.reply_text(
        reply_text,
        parse_mode=ParseMode.HTML,
        disable_web_page_preview=True # Prevents link preview for the reply
    )

@bot_is_authorized
async def set_sr_content(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Usage: /setsr [Your message with line breaks]
    Saves custom SR instructions.
    """
    if not update or not update.message:
        return

    raw_text = update.message.text
    parts = raw_text.split(None, 1)

    if len(parts) < 2:
        await update.message.reply_text(
            "<b>Usage:</b>\n/setsr [Your message]\n\n<i>Example: /setsr Your likes are hidden. Send a video proof.</i>",
            parse_mode=ParseMode.HTML
        )
        return

    content = parts[1]
    chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c, conn = get_db_cursor(context), get_db_connection(context)

    try:
        c.execute("UPDATE group_settings SET sr_content = ? WHERE chat_id = ?", (content, chat_id))
        # If no row exists yet for this group, create one
        if c.rowcount == 0:
            c.execute("INSERT INTO group_settings (chat_id, tracking_link, sr_content) VALUES (?, ?, ?)",
                      (chat_id, DEFAULT_TRACKING_LINK, content))
        conn.commit()

        await update.message.reply_text(f"✅ <b>SR Message Updated:</b>\n\n{content}", parse_mode=ParseMode.HTML)
    except Exception as e:
        logger.error(f"Error in setsr: {e}")
        await update.message.reply_text("❌ Failed to save SR content.")

@bot_is_authorized
async def sr(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update or not update.message:
        return
        
    if not update.message.reply_to_message:
        await update.message.reply_text("⚠️ Reply to a user's message to add them to the SR list.")
        return

    c, conn = get_db_cursor(context), get_db_connection(context)
    user = update.message.reply_to_message.from_user
    chat_id = get_effective_chat_id(update.effective_chat.id, context)

    # 1. Add to SR List
    c.execute("INSERT OR REPLACE INTO srlist (chat_id, telegram_user, telegram_name) VALUES (?, ?, ?)", 
              (chat_id, str(user.id), user.full_name))
    conn.commit()

    # 2. Fetch Custom SR Content
    c.execute("SELECT sr_content FROM group_settings WHERE chat_id = ?", (chat_id,))
    row = c.fetchone()
    
    # Default message if none is set
    default_msg = "your likes are not visible.\nSend a screen recording with a visible profile."
    sr_text = row[0] if row and row[0] else default_msg

    # 3. Send as Reply with Clickable Mention
    response = f"⚠️ {tg_mention(user.full_name, user.id)} {sr_text}"
    await update.message.reply_text(response, parse_mode=ParseMode.HTML)

@bot_is_authorized
async def rsr(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Removes a user from the SR list."""
    if not update.message.reply_to_message:
        await update.message.reply_text("⚠️ Reply to a user's message to remove them from the SR list.")
        return

    c = get_db_cursor(context)
    conn = get_db_connection(context)
    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    target_user = update.message.reply_to_message.from_user

    deleted_count = c.execute("DELETE FROM srlist WHERE chat_id = ? AND telegram_user = ?",
                              (effective_chat_id, str(target_user.id))).rowcount
    conn.commit()

    if deleted_count > 0:
        # Removed markdown bolding
        await update.message.reply_text(f"✅ {tg_mention(target_user.full_name, target_user.id)} has been removed from the SR list.", parse_mode=ParseMode.HTML)
    else:
        # Removed markdown bolding
        await update.message.reply_text(f"ℹ️ {tg_mention(target_user.full_name, target_user.id)} was not found in the SR list.", parse_mode=ParseMode.HTML)


@bot_is_authorized
async def srlist(update: Update, context: ContextTypes.DEFAULT_TYPE):
    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    c.execute("SELECT telegram_user, telegram_name FROM srlist WHERE chat_id = ?", (effective_chat_id,))
    rows = c.fetchall()
    if not rows:
        await update.message.reply_text("✅ SR list is empty.")
        return

    # Removed emoji from the title
    msg = f"{to_sans_serif_monospace('SR List (Pending Recordings)')}\n"
    msg += "━━━━━━━━━━━━━━━\n"

    # Removed numbering (idx) and emoji
    for tg_user, name in rows:
        msg += f"{tg_mention(name, tg_user)}\n"

    await update.message.reply_text(msg, parse_mode=ParseMode.HTML)

@bot_is_authorized
async def lock_chat(update: Update, context: ContextTypes.DEFAULT_TYPE):
    # 1. Define 'chat' first so we can use it
    chat = update.effective_chat
    if not chat:
        return

    # 2. AUTO-DELETE the /l command immediately
    try:
        await update.message.delete()
    except Exception:
        pass 

    effective_chat_id = get_effective_chat_id(chat.id, context)

    # 3. Disable the chat
    await disable_chat(chat)

    # 4. Edit the chat title
    new_title = chat.title.replace("[OPEN]", "").replace("[CLOSED]", "").strip() + " [CLOSED]"
    try:
        await chat.set_title(new_title)
    except BadRequest as e:
        logger.warning(f"Could not set title for {effective_chat_id} after lock: {e}")

    # 5. Send the Close Media
    c = get_db_cursor(context)
    c.execute("SELECT close_gif_file_id FROM group_gifs WHERE chat_id = ?", (effective_chat_id,))
    row = c.fetchone()
    media_to_send = row[0] if row and row[0] else DEFAULT_CLOSE_GIF_FILE_ID

    try:
        # Try sending as animation first
        await context.bot.send_animation(effective_chat_id, animation=media_to_send)
    except Exception:
        # Fallback to plain message if media fails
        await context.bot.send_message(chat_id=effective_chat_id, text="🔒 Session Closed.")

    # 6. Send the lock notification
    lock_message_text = "🔒 Wait for TL update."
    await context.bot.send_message(chat_id=effective_chat_id, text=lock_message_text)

    logger.info(f"Chat {effective_chat_id} locked manually.")


@bot_is_authorized
async def connect_group(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    c = get_db_cursor(context)
    conn = get_db_connection(context)

    if not context.args:
        await update.message.reply_text("Usage: /connect <target\\_group\\_id>", parse_mode="MarkdownV2") # Escape for MarkdownV2
        return
    try:
        target_chat_id = int(context.args[0])
        if target_chat_id > 0:
            await update.message.reply_text("⚠️ Error: Target ID must be a valid group ID (e.g., -100123456).")
            return
    except (ValueError, IndexError):
        await update.message.reply_text("⚠️ Invalid Target Group ID. It must be a number.")
        return
    c.execute("INSERT OR REPLACE INTO group_connections (chat_id, target_chat_id) VALUES (?, ?)", (chat_id, target_chat_id))
    conn.commit()
    await update.message.reply_text(f"🔗 This group's data is now connected to group {target_chat_id}.", parse_mode=ParseMode.HTML)

@bot_is_authorized
async def disconnect_group(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    c = get_db_cursor(context)
    conn = get_db_connection(context)
    c.execute("DELETE FROM group_connections WHERE chat_id = ?", (chat_id,))
    conn.commit()
    await update.message.reply_text("🔌 This group is now disconnected and will use its own local data.")

@bot_is_authorized
async def connection_status(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    c = get_db_cursor(context)
    c.execute("SELECT target_chat_id FROM group_connections WHERE chat_id = ?", (chat_id,))
    row = c.fetchone()
    if row: await update.message.reply_text(f"🔗 This group shares data with group {row[0]}.", parse_mode=ParseMode.HTML)
    else: await update.message.reply_text("🏠 This group is using its own local data.")

@bot_is_authorized
async def tag_all_users(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Tags all unique users who participated in the session."""
    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)

    # This dictionary will store the best available info for each user ID
    # We use a dict to automatically handle duplicates
    user_details = {}

    # 1. Get users from 'links' table (best info, has username)
    c.execute("SELECT DISTINCT telegram_user, telegram_name, telegram_username FROM links WHERE chat_id = ?", (effective_chat_id,))
    for user_id, name, username in c.fetchall():
        if user_id not in user_details:
            user_details[user_id] = {'name': name, 'username': username}

    # 2. Get users from 'srlist' table (second best info)
    c.execute("SELECT telegram_user, telegram_name FROM srlist WHERE chat_id = ?", (effective_chat_id,))
    for user_id, name in c.fetchall():
        if user_id not in user_details: # Only add if we don't already have them
            user_details[user_id] = {'name': name, 'username': None}

    # 3. Get users from 'status' table (least info, just the ID)
    c.execute("SELECT DISTINCT telegram_user FROM status WHERE chat_id = ?", (effective_chat_id,))
    for (user_id,) in c.fetchall():
        if user_id not in user_details: # Only add if we don't know them at all
            user_details[user_id] = {'name': f"User {user_id}", 'username': None} # Fallback name

    if not user_details:
        await update.message.reply_text("• No participating users found in this session to tag.")
        return

    mentions = []
    # Now build the mention list from our complete user_details dict
    for user_id, details in user_details.items():
        if details['username']:
            # User has a public username, format it as @username
            mentions.append(f"@{details['username']}")
        else:
            # User does not have a public username, use the clickable mention helper
            mentions.append(tg_mention(details['name'], user_id))

    # --- Message Chunking for large groups ---
    header = f"🔔 {to_sans_serif_monospace('Tagging All Session Participants')} ({len(user_details)})\n\n"
    current_message = header
    MESSAGE_LIMIT = 4096 # Telegram message character limit

    for mention in mentions:
        # Check if adding the next mention exceeds the limit
        # +1 for the space
        if len(current_message) + len(mention) + 1 > MESSAGE_LIMIT:
            # Send the current chunk
            await update.message.reply_text(current_message, parse_mode=ParseMode.HTML)
            # Start a new message
            current_message = ""

        current_message += f"{mention} " # Add the mention with a space

    # Send the last remaining message chunk
    if current_message != header and current_message.strip(): # Check if there's content besides the header
        await update.message.reply_text(current_message.strip(), parse_mode=ParseMode.HTML)

@bot_is_authorized
async def manual_add_to_unsafe(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Command: /usf - Adds user back to unsafe list.
    Now replies to the command message.
    """
    if not update or not update.message:
        return

    user_id, name, eid = get_moderation_target(update, context)

    if not user_id:
        msg = await update.message.reply_text("❌ User not found. Reply to them or use @username.")
        context.job_queue.run_once(delete_message_job, 5, data={'chat_id': update.effective_chat.id, 'message_id': msg.message_id})
        return

    c, conn = get_db_cursor(context), get_db_connection(context)

    try:
        c.execute("SELECT 1 FROM links WHERE chat_id = ? AND telegram_user = ?", (eid, user_id))
        if not c.fetchone():
            c.execute(
                "INSERT INTO links (chat_id, telegram_user, telegram_name, twitter_user, full_link) VALUES (?, ?, ?, ?, ?)",
                (eid, user_id, name, "manual_reset", "https://x.com/manual")
            )

        c.execute("DELETE FROM status WHERE chat_id = ? AND telegram_user = ?", (eid, user_id))
        c.execute("INSERT OR REPLACE INTO status (chat_id, telegram_user, completed) VALUES (?, ?, 0)", (eid, user_id))
        conn.commit()

        # Replaces context.bot.send_message with update.message.reply_text
        response = f"⚠️ {tg_mention(name, user_id)} has been moved to the UNSAFE list."
        await update.message.reply_text(response, parse_mode=ParseMode.HTML)
        
        logger.info(f"Admin manually marked {user_id} as unsafe in chat {eid}")

    except Exception as e:
        logger.error(f"Error in /usf command: {e}")
        await update.message.reply_text("❌ Database error.")
             

@bot_is_authorized
async def unsafe_pin(update: Update, context: ContextTypes.DEFAULT_TYPE):
    eid = get_effective_chat_id(update.effective_chat.id, context)
    message_to_send = await _generate_unsafe_list_message(eid, context)

    try:
        sent_msg = await update.message.reply_text(
            text=message_to_send,
            parse_mode=ParseMode.HTML,
            link_preview_options=LinkPreviewOptions(is_disabled=True) # Add this
        )
        await context.bot.pin_chat_message(chat_id=update.effective_chat.id, message_id=sent_msg.message_id)
    except Exception as e:
        logger.error(f"Error in /unsafepin: {e}")
 

@bot_is_authorized
async def unsafe(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Command: /unsafe - Sends the formatted list as a reply.
    """
    if not update or not update.message:
        return

    # Get the correct chat ID (handles connected groups)
    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    
    # Generate the text using the helper above
    message_to_send = await _generate_unsafe_list_message(effective_chat_id, context)
    
    # Send the reply with modern Link Preview disabling
    await update.message.reply_text(
        text=message_to_send, 
        parse_mode=ParseMode.HTML,
        link_preview_options=LinkPreviewOptions(is_disabled=True)
    )
@bot_is_authorized
async def track_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Starts tracking phase with Video-Only permissions.
    Replies to the command with the tracking message.
    """
    chat_id = update.effective_chat.id
    eid = get_effective_chat_id(chat_id, context)
    session_phases = get_session_phases(context)
    c = get_db_cursor(context)
    conn = get_db_connection(context)

    # 1. Update Phase to 'done'
    session_phases[eid] = "done"
    c.execute("INSERT OR REPLACE INTO session_state (chat_id, phase) VALUES (?, ?)", (eid, "done"))
    conn.commit()

    # 2. Set Video-Only Permissions
    chat = await context.bot.get_chat(eid)
    await set_video_only_tracking_permissions(chat)

    # 3. Handle Title
    if "[OPEN]" in chat.title:
        try: await chat.set_title(chat.title.replace("[OPEN]", "[CLOSED]"))
        except Exception: pass
    elif "[CLOSED]" not in chat.title:
        try: await chat.set_title(chat.title.strip() + " [CLOSED]")
        except Exception: pass

    # 4. Prepare Tracking Message
    c.execute("SELECT tracking_link, tracking_content FROM group_settings WHERE chat_id = ?", (eid,))
    row = c.fetchone()
    
    tracking_link = row[0] if row and row[0] else DEFAULT_TRACKING_LINK
    custom_content = row[1] if row and row[1] else "Repost all posts of the TL account and\nDrop 'done' (or ad ,'completed') with SR to be marked safe ✅"
    
    # Optional: Add IST Deadline
    deadline_str = ""
    try:
        ist_tz = pytz.timezone("Asia/Kolkata")
        deadline_time = datetime.now(ist_tz) + timedelta(hours=1)
        deadline_str = f"\n\n⚠️ DEADLINE: {deadline_time.strftime('%I:%M %p %Z')}"
    except: pass

    message_text = f"Timeline Updated 👇\n\n{tracking_link}\n\n{custom_content}{deadline_str}"

    # 5. Reply to the /trackingrt command and Pin it
    try:
        sent_message = await update.message.reply_text(
            text=message_text, 
            disable_web_page_preview=True,
            parse_mode=ParseMode.HTML
        )
        await context.bot.pin_chat_message(chat_id=chat_id, message_id=sent_message.message_id)
    except Exception as e:
        logger.error(f"Error in trackingrt: {e}")
 # === MESSAGE HANDLERS (Updated with Accurate X Extraction) ===

async def track_message(update: Update, context: ContextTypes.DEFAULT_TYPE):
    try:
        # ADD THIS CHECK: Ignore updates that aren't fresh text messages
        if not update.message or not update.message.text:
            return

        if not update.effective_chat:
            return

        eid = get_effective_chat_id(update.effective_chat.id, context)
        phase = get_session_phases(context).get(eid)
        if phase not in ["links", "done"]:
            return

        user = update.message.from_user
        text = (update.message.text or "") + " " + (update.message.caption or "")
        c, conn = get_db_cursor(context), get_db_connection(context)

        # 1. PERMANENT USER HISTORY
        uname = user.username.lower() if user.username else None
        c.execute("""INSERT OR REPLACE INTO user_history (telegram_id, username, full_name, last_seen) 
                     VALUES (?, ?, ?, CURRENT_TIMESTAMP)""", 
                  (str(user.id), uname, user.full_name))
        conn.commit()

        # 2. Privilege Check (Owner or Admin)
        is_privileged = (user.id == OWNER_ID)
        if not is_privileged:
            try:
                member = await update.effective_chat.get_member(user.id)
                if member.status in [ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER]:
                    is_privileged = True
            except:
                pass

        # --- PHASE: LINKS ---
        if phase == "links":
            matches = twitter_regex.findall(text)
            if matches:
                # 3. "ONE LINK ONLY" (Skipped for Admins/Owner)
                if not is_privileged:
                    c.execute("SELECT 1 FROM links WHERE chat_id = ? AND telegram_user = ?", (eid, str(user.id)))
                    if c.fetchone():
                        try: await update.message.delete()
                        except: pass
                        warning = await context.bot.send_message(
                            chat_id=update.effective_chat.id,
                            text=f"⚠️ {tg_mention(user.full_name, user.id)}, only one link allowed per session!",
                            parse_mode=ParseMode.HTML
                        )
                        context.job_queue.run_once(delete_message_job, 5, data={'chat_id': eid, 'message_id': warning.message_id})
                        return

                for m in matches:
                    full_link = m[0]
                    x_username = get_x_username_accurately(full_link).lower()

                    # 4. BLACKLIST CHECK (Always runs)
                    c.execute("SELECT 1 FROM prohibited_x WHERE twitter_user = ?", (x_username,))
                    if c.fetchone():
                        admins = await _get_admin_mentions(eid, context)
                        await update.message.reply_text(f"🚫 <b>PROHIBITED</b>\n@{x_username} is blacklisted.\n\n.: {admins}", parse_mode=ParseMode.HTML)
                        return

                    # 5. FRAUD CHECK (Skipped for Admins/Owner)
                    if not is_privileged:
                        c.execute("SELECT telegram_user, telegram_name FROM links WHERE chat_id = ? AND twitter_user = ?", (eid, x_username))
                        existing_record = c.fetchone()

                        # If someone else already used this link
                        if existing_record and str(existing_record[0]) != str(user.id):
                            admins = await _get_admin_mentions(eid, context)
                            display_name = f"@{x_username}" if not x_username.startswith("id_") else f"Post ID {x_username.replace('id_', '')}"
                            
                            await update.message.reply_text(
                                f"🚨 <b>FRAUD DETECTED</b>\n{display_name} was already dropped by {tg_mention(existing_record[1], existing_record[0])}!\n\n.: {admins}",
                                parse_mode=ParseMode.HTML
                            )
                            return

                # 6. STORE THE LINK
                for m in matches:
                    x_username = get_x_username_accurately(m[0]).lower()
                    c.execute(
                        "INSERT INTO links (chat_id, telegram_user, telegram_name, telegram_username, twitter_user, full_link) VALUES (?, ?, ?, ?, ?, ?)",
                        (eid, str(user.id), user.full_name, uname, x_username, m[0])
                    )
                conn.commit()

        # --- PHASE: DONE ---
        elif phase == "done" and re.search(r"\b(done|ad|dn|completed)\b", text, re.I):
            c.execute("INSERT OR REPLACE INTO status (chat_id, telegram_user, completed, last_done) VALUES (?, ?, 1, CURRENT_TIMESTAMP)", (eid, str(user.id)))
            conn.commit()
            
            c.execute("SELECT twitter_user, full_link FROM links WHERE chat_id = ? AND telegram_user = ? ORDER BY id DESC LIMIT 1", (eid, str(user.id)))
            main = c.fetchone()
            reply = f"𝕏 ɪᴅ :- <a href='{main[1]}'>@{main[0]}</a>" if main else f"✅ {tg_mention(user.full_name, user.id)} marked safe."
            await update.message.reply_text(reply, parse_mode=ParseMode.HTML, disable_web_page_preview=True)

    except Exception:
        logger.error(f"Error in track_message: {traceback.format_exc()}")

async def handle_media_completion(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.message or not update.effective_chat: return
    is_authorized, _ = await is_bot_authorized_in_chat(update.effective_chat)
    if not is_authorized: return

    effective_chat_id = get_effective_chat_id(update.effective_chat.id, context)
    current_phase = get_session_phases(context).get(effective_chat_id, None)

    if current_phase != "done": return
    user = update.message.from_user

    c = get_db_cursor(context)
    conn = get_db_connection(context)

    c.execute("SELECT 1 FROM srlist WHERE chat_id = ? AND telegram_user=?", (effective_chat_id, str(user.id)))
    is_in_srlist = c.fetchone()
    c.execute("INSERT OR REPLACE INTO status (chat_id, telegram_user, completed, last_done) VALUES (?, ?, 1, CURRENT_TIMESTAMP)",(effective_chat_id, str(user.id)))

    if is_in_srlist:
        c.execute("DELETE FROM srlist WHERE chat_id = ? AND telegram_user=?", (effective_chat_id, str(user.id)))
        conn.commit()
        await update.message.reply_text("✅ Screen recording received. Marked 'done' and removed from SR list.")
    else:
        conn.commit()
        main = get_main_link(effective_chat_id, str(user.id), context)

        if main:
            # Displays the real X ID correctly formatted
            reply_text = f"𝕏 ɪᴅ :- <a href='{main[1]}'>@{main[0]}</a>"
        else:
            reply_text = "✅️ Media received. Marked as done."

        await update.message.reply_text(
            reply_text,
            parse_mode=ParseMode.HTML,
            disable_web_page_preview=True
        )
def get_target_user_info(target: str, context: ContextTypes.DEFAULT_TYPE):
    """Returns (user_id, name) from a numeric ID or @username by checking the database."""
    c = get_db_cursor(context)
    user_id = None
    name = "Unknown User"

    if target.startswith('@'):
        username = target.replace('@', '').lower()
        # Search the links table where we store username -> ID mapping
        c.execute("SELECT telegram_user, telegram_name FROM links WHERE telegram_username = ? LIMIT 1", (username,))
        row = c.fetchone()
        if row:
            user_id, name = row[0], row[1]
    else:
        try:
            user_id = str(int(target))
            c.execute("SELECT telegram_name FROM links WHERE telegram_user = ? LIMIT 1", (user_id,))
            row = c.fetchone()
            if row: name = row[0]
        except ValueError:
            return None, None
    return user_id, name
async def parse_duration(duration_str):
    match = re.match(r"(\d+)([dhm])", duration_str.lower())
    if not match: return None
    val, unit = int(match.group(1)), match.group(2)
    if unit == 'd': return datetime.utcnow() + timedelta(days=val)
    if unit == 'h': return datetime.utcnow() + timedelta(hours=val)
    if unit == 'm': return datetime.utcnow() + timedelta(minutes=val)
    return None

@bot_is_authorized
async def mute_user(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Usage:
    /m (as a reply) -> Mutes permanently
    /m 2d (as a reply) -> Mutes for 2 days
    /m @username 3d -> Mutes user for 3 days
    """
    user_id, name, target_chat = get_moderation_target(update, context)

    if not user_id:
        await update.message.reply_text("❌ Target user not found. Reply to a message or use @username/ID.")
        return

    # Check if a duration was provided (e.g., /m 2d or /m @user 2d)
    # If the first arg is a username, the duration is the second arg.
    # If it's a reply, the duration is the first arg.
    duration_input = None
    if context.args:
        # If the first arg isn't the duration (it might be the @username), check the second
        if re.match(r"^\d+[dhm]$", context.args[0].lower()):
            duration_input = context.args[0].lower()
        elif len(context.args) > 1 and re.match(r"^\d+[dhm]$", context.args[1].lower()):
            duration_input = context.args[1].lower()

    if duration_input:
        duration_dt = await parse_duration(duration_input)
        until_ts = int(duration_dt.timestamp())
        display_time = duration_input
    else:
        # PERMANENT MUTE logic
        # Telegram interprets until_date > 366 days or < 30 seconds as "forever"
        until_ts = int((datetime.utcnow() + timedelta(days=366)).timestamp())
        display_time = "."

    try:
        await context.bot.restrict_chat_member(
            chat_id=target_chat,
            user_id=int(user_id),
            permissions=ChatPermissions(can_send_messages=False),
            until_date=until_ts
        )

        # Record in DB (using 0 or a very high TS to indicate permanent in your records)
        c, conn = get_db_cursor(context), get_db_connection(context)
        c.execute("INSERT OR REPLACE INTO moderation (user_id, action, until_date) VALUES (?, ?, ?)",
                  (user_id, 'mute', until_ts))
        conn.commit()

        location = "" if target_chat == update.effective_chat.id else f" in group {target_chat}"
        await update.message.reply_text(
            f"🔇 {tg_mention(name, user_id)} has been muted {display_time}{location}.",
            parse_mode=ParseMode.HTML
        )
    except Exception as e:
        logger.error(f"Mute error: {e}")
        await update.message.reply_text(f"❌ Failed to mute: {e}")

@bot_is_authorized
async def unmute_user(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Usage: /un (as a reply) or /un @username
    Restores full messaging and media permissions.
    """
    user_id, name, target_chat = get_moderation_target(update, context)

    if not user_id:
        await update.message.reply_text("❌ Target user not found. Reply to them or use @username/ID.")
        return

    try:
        # Define FULL permissions to restore everything
        full_permissions = ChatPermissions(
            can_send_messages=True,
            can_send_audios=True,
            can_send_documents=True,
            can_send_photos=True,
            can_send_videos=True,
            can_send_video_notes=True,
            can_send_voice_notes=True,
            can_send_polls=True,
            can_send_other_messages=True,
            can_add_web_page_previews=True,
            can_change_info=True,  # Usually kept False for non-admins
            can_invite_users=True,
            can_pin_messages=True   # Usually kept False for non-admins
        )

        # Apply the full permission set
        await context.bot.restrict_chat_member(
            chat_id=target_chat,
            user_id=int(user_id),
            permissions=full_permissions
        )

        # Remove from the persistent moderation database
        c, conn = get_db_cursor(context), get_db_connection(context)
        c.execute("DELETE FROM moderation WHERE user_id = ?", (user_id,))
        conn.commit()

        location = "" if target_chat == update.effective_chat.id else f" in group {target_chat}"
        await update.message.reply_text(
            f"🔊 {tg_mention(name, user_id)} has been unmuted.",
            parse_mode=ParseMode.HTML
        )
    except Exception as e:
        logger.error(f"Unmute error: {e}")
        await update.message.reply_text(f"❌ Failed to unmute: {e}")

@bot_is_authorized
async def ban_user(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """ /b @username or /b (as reply) """
    await delete_triggering_command(update)
    user_id, name, target_chat = get_moderation_target(update, context)
    
    if not user_id:
        msg = await context.bot.send_message(update.effective_chat.id, "❌ User not found in permanent history.")
        context.job_queue.run_once(delete_message_job, 5, data={'chat_id': update.effective_chat.id, 'message_id': msg.message_id})
        return

    try:
        await context.bot.ban_chat_member(chat_id=target_chat, user_id=int(user_id))
        await context.bot.send_message(update.effective_chat.id, f"🚫 {tg_mention(name, user_id)} has been banned.", parse_mode=ParseMode.HTML)
    except Exception as e:
        await context.bot.send_message(update.effective_chat.id, f"❌ Ban failed: {e}")

@bot_is_authorized
async def unban_user(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """ /ub @username or /ub (as reply) """
    await delete_triggering_command(update)
    user_id, name, target_chat = get_moderation_target(update, context)
    
    if not user_id: return

    try:
        await context.bot.unban_chat_member(chat_id=target_chat, user_id=int(user_id))
        await context.bot.send_message(update.effective_chat.id, f"✅ {tg_mention(name, user_id)} has been unbanned.", parse_mode=ParseMode.HTML)
    except Exception as e:
        await context.bot.send_message(update.effective_chat.id, f"❌ Unban failed: {e}")
@bot_is_authorized
async def set_rules(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Saves chat rules while preserving exact line breaks and word spacing.
    """
    raw_text = update.message.text
    # Splits only once: [command, everything_else]
    parts = raw_text.split(None, 1)

    if len(parts) < 2:
        await update.message.reply_text("⚠️ <b>Usage:</b>\n/setrules [your rules text with spacing]", parse_mode=ParseMode.HTML)
        return

    rules_content = parts[1]
    chat_id = update.effective_chat.id

    c = get_db_cursor(context)
    conn = get_db_connection(context)

    try:
        c.execute("INSERT OR REPLACE INTO chat_rules (chat_id, rules) VALUES (?, ?)", (chat_id, rules_content))
        conn.commit()

        await update.message.reply_text("✅ <b>Rules updated :</b>")
        # Send the rules back so you can verify the spacing is correct
        await update.message.reply_text(rules_content)
    except Exception as e:
        logger.error(f"Error saving rules: {e}")
        await update.message.reply_text("❌ Database error when saving rules.")

async def show_rules(update: Update, context: ContextTypes.DEFAULT_TYPE):
    c = get_db_cursor(context)
    c.execute("SELECT rules FROM chat_rules WHERE chat_id = ?", (update.effective_chat.id,))
    row = c.fetchone()

    if row:
        # row[0] contains the exact string with original line breaks
        await update.message.reply_text(row[0])
    else:
        await update.message.reply_text("No rules set for this group.")
@bot_is_authorized
async def set_custom_x(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Saves custom responses (e.g., /setx1) preserving all spacing.
    Deletes the /setxN command immediately.
    """
    # Delete the configuration command (/setx1 ...)
    await delete_triggering_command(update)

    raw_text = update.message.text
    parts = raw_text.split(None, 1)
    
    # Extract the key (e.g., 'x1' from '/setx1')
    command_used = parts[0].lower()
    cmd_key = command_used.replace('/set', '').replace('/', '')

    if len(parts) < 2:
        msg = await context.bot.send_message(
            chat_id=update.effective_chat.id, 
            text=f"⚠️ Usage: <code>/{command_used} [your text]</code>",
            parse_mode=ParseMode.HTML
        )
        context.job_queue.run_once(delete_message_job, 5, data={'chat_id': update.effective_chat.id, 'message_id': msg.message_id})
        return

    content = parts[1]
    chat_id = update.effective_chat.id
    c, conn = get_db_cursor(context), get_db_connection(context)

    try:
        c.execute("INSERT OR REPLACE INTO custom_commands (chat_id, cmd, content) VALUES (?, ?, ?)",
                  (chat_id, cmd_key, content))
        conn.commit()

        # Temporary confirmation
        confirm = await context.bot.send_message(chat_id, f"✅ Command <code>/{cmd_key}</code> stored.", parse_mode=ParseMode.HTML)
        context.job_queue.run_once(delete_message_job, 5, data={'chat_id': chat_id, 'message_id': confirm.message_id})
    except Exception as e:
        logger.error(f"Error in set_custom_x: {e}"
    
        )
# === ⏰ DYNAMIC SCHEDULING HANDLERS ⏰ ===

@bot_is_authorized
async def set_session_time(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Usage: /time label hh:mm (e.g., /time morning 09:00)"""
    if len(context.args) < 2:
        await update.message.reply_text("<b>Usage:</b> /time <label> <hh:mm>\nExample: /time morning 09:00", parse_mode=ParseMode.HTML)
        return

    label = context.args[0].lower()
    time_str = context.args[1]
    chat_id = get_effective_chat_id(update.effective_chat.id, context)

    # Validate time format
    if not re.match(r"^\d{2}:\d{2}$", time_str):
        await update.message.reply_text("❌ Invalid time format. Use HH:MM (24-hour).")
        return

    c, conn = get_db_cursor(context), get_db_connection(context)
    try:
        c.execute("INSERT OR REPLACE INTO group_schedules (chat_id, session_label, session_time) VALUES (?, ?, ?)",
                  (chat_id, label, time_str))
        conn.commit()

        # Refresh the active job queue with the new schedule
        await refresh_bot_schedules(context)

        await update.message.reply_text(f"✅ Session <b>{label}</b> scheduled for <b>{time_str} IST</b>.", parse_mode=ParseMode.HTML)
    except Exception as e:
        logger.error(f"Error setting schedule: {e}")
        await update.message.reply_text("❌ Database error occurred.")

@bot_is_authorized
async def list_schedules(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Displays all active schedules for the current group."""
    chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)

    c.execute("SELECT session_label, session_time FROM group_schedules WHERE chat_id = ? ORDER BY session_time", (chat_id,))
    rows = c.fetchall()

    if not rows:
        await update.message.reply_text("📅 No automated sessions are scheduled for this group.")
        return

    msg = f"📋 {to_sans_serif_monospace('ACTIVE SCHEDULES')}\n"
    msg += "━━━━━━━━━━━━━━━\n"
    for label, time_val in rows:
        msg += f"• <b>{label.upper()}</b>: {time_val} IST\n"

    await update.message.reply_text(msg, parse_mode=ParseMode.HTML)

@bot_is_authorized
async def cancel_session(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Usage: /ctime label (e.g., /ctime morning)"""
    if not context.args:
        await update.message.reply_text("<b>Usage:</b> /ctime <label>\nExample: /ctime morning", parse_mode=ParseMode.HTML)
        return

    label = context.args[0].lower()
    chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c, conn = get_db_cursor(context), get_db_connection(context)

    c.execute("DELETE FROM group_schedules WHERE chat_id = ? AND session_label = ?", (chat_id, label))
    if c.rowcount > 0:
        conn.commit()
        await refresh_bot_schedules(context)
        await update.message.reply_text(f"🗑️ Session <b>{label}</b> has been removed.", parse_mode=ParseMode.HTML)
    else:
        await update.message.reply_text(f"❓ Could not find a session with label '{label}'.")
async def refresh_bot_schedules(context: ContextTypes.DEFAULT_TYPE):
    """Re-loads all scheduled sessions from the database into the active JobQueue."""
    job_queue = context.job_queue
    c = get_db_cursor(context)

    # 1. Remove existing dynamic jobs to prevent duplicates
    for job in job_queue.jobs():
        if "dyn_session_" in job.name:
            job.schedule_removal()

    # 2. Load all times from the database
    c.execute("SELECT chat_id, session_label, session_time FROM group_schedules")
    ist = pytz.timezone("Asia/Kolkata")

    for chat_id, label, t_str in c.fetchall():
        try:
            h, m = map(int, t_str.split(':'))
            t_aware = time(hour=h, minute=m, tzinfo=ist)

            job_name = f"dyn_session_{chat_id}_{label}"
            # This schedules the session transition logic
            job_queue.run_daily(run_automated_session, time=t_aware, data={'chat_id': chat_id}, name=job_name)
            logger.info(f"Dynamically scheduled session '{label}' for {chat_id} at {t_str}")
        except Exception as e:
            logger.error(f"Failed to schedule dynamic job {label}: {e}")
@bot_is_authorized
async def users(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Shows total unique users in the current session."""
    eid = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    c.execute("SELECT COUNT(DISTINCT telegram_user) FROM links WHERE chat_id = ?", (eid,))
    total = c.fetchone()[0]
    await update.message.reply_text(f"📊 {to_sans_serif_monospace('Total Users:')} {total}")

@bot_is_authorized
async def get_links(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Shows the links dropped by users."""
    eid = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    c.execute("SELECT DISTINCT telegram_user, telegram_name, twitter_user, full_link FROM links WHERE chat_id = ?", (eid,))
    rows = c.fetchall()
    if not rows:
        await update.message.reply_text("• No links found.")
        return
    msg = f"📋 {to_sans_serif_monospace('User Links')}\n━━━━━━━━━━━━━━━\n"
    for idx, (tg_id, name, tw_user, link) in enumerate(rows, 1):
        msg += f"{idx}. {tg_mention(name, tg_id)} → <a href='{link}'>@{tw_user}</a>\n"
    await update.message.reply_text(msg, parse_mode=ParseMode.HTML, disable_web_page_preview=True)

@bot_is_authorized
async def multiple_link(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Detects users drop multiple links or different users using same X ID."""
    eid = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    c.execute("SELECT telegram_user, telegram_name, twitter_user FROM links WHERE chat_id = ?", (eid,))
    rows = c.fetchall()

    # Logic for multi-link detection
    user_map = {}
    tw_map = {}
    for uid, name, tw in rows:
        user_map.setdefault(uid, set()).add(tw)
        tw_map.setdefault(tw, set()).add(uid)

    msg = "🚨 <b>FRAUD CHECK</b>\n\n"
    found = False
    for uid, tws in user_map.items():
        if len(tws) > 1:
            msg += f"• User {uid} dropped {len(tws)} links.\n"
            found = True
    if not found: msg += "✅ No fraud detected."
    await update.message.reply_text(msg, parse_mode=ParseMode.HTML)
@bot_is_authorized
async def set_rules(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Saves rules while preserving exact line breaks and spacing.
    Automatically deletes the /setrules command.
    """
    # 1. DELETE the command immediately
    try:
        await update.message.delete()
    except Exception:
        pass

    raw_text = update.message.text
    # Split only once: parts[0] is '/setrules', parts[1] is the rest of the text
    parts = raw_text.split(None, 1)

    if len(parts) < 2:
        msg = await context.bot.send_message(
            chat_id=update.effective_chat.id,
            text="⚠️ <b>Usage:</b>\n<code>/setrules [Your Rules Text]</code>",
            parse_mode=ParseMode.HTML
        )
        context.job_queue.run_once(delete_message_job, 5, data={'chat_id': update.effective_chat.id, 'message_id': msg.message_id})
        return

    # This variable now contains all your spacing and line breaks
    rules_content = parts[1]
    chat_id = update.effective_chat.id

    c = get_db_cursor(context)
    conn = get_db_connection(context)

    try:
        c.execute("INSERT OR REPLACE INTO chat_rules (chat_id, rules) VALUES (?, ?)", (chat_id, rules_content))
        conn.commit()

        # Confirm to admin that it's saved (this confirmation deletes itself)
        confirm = await context.bot.send_message(chat_id, "✅ <b>Rules updated .</b>", parse_mode=ParseMode.HTML)
        context.job_queue.run_once(delete_message_job, 5, data={'chat_id': chat_id, 'message_id': confirm.message_id})
        
    except Exception as e:
        logger.error(f"Error saving rules: {e}")
        await context.bot.send_message(chat_id, "❌ Database error when saving rules.")

async def show_rules(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Shows rules as they were saved."""
    # 1. ADD THIS SAFETY CHECK
    if not update or not update.message:
        return

    c = get_db_cursor(context)
    c.execute("SELECT rules FROM chat_rules WHERE chat_id = ?", (update.effective_chat.id,))
    row = c.fetchone()

    if row:
        await update.message.reply_text(row[0])
    else:
        await update.message.reply_text("No rules set for this group.")

@bot_is_authorized
async def set_custom_x(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Saves custom responses (e.g., /setx1, /setx2) preserving all spacing.
    Automatically detects the key (x1, x2, etc.) from the command used.
    """
    # 1. DELETE the /setxN command immediately
    await delete_triggering_command(update)

    raw_text = update.message.text
    # Split once to separate command from content
    parts = raw_text.split(None, 1)
    
    # Extract the key (e.g., 'x1' from '/setx1')
    command_used = parts[0].lower()
    cmd_key = command_used.replace('/set', '').replace('/', '')

    if len(parts) < 2:
        msg = await context.bot.send_message(
            chat_id=update.effective_chat.id, 
            text=f"⚠️ Usage: <code>/{command_used} [your text]</code>",
            parse_mode=ParseMode.HTML
        )
        context.job_queue.run_once(delete_message_job, 5, data={'chat_id': update.effective_chat.id, 'message_id': msg.message_id})
        return

    content = parts[1]
    chat_id = update.effective_chat.id
    c, conn = get_db_cursor(context), get_db_connection(context)

    try:
        c.execute("INSERT OR REPLACE INTO custom_commands (chat_id, cmd, content) VALUES (?, ?, ?)",
                  (chat_id, cmd_key, content))
        conn.commit()

        confirm = await context.bot.send_message(chat_id, f"✅ Command <code>/{cmd_key}</code> stored with exact spacing.", parse_mode=ParseMode.HTML)
        context.job_queue.run_once(delete_message_job, 5, data={'chat_id': chat_id, 'message_id': confirm.message_id})
    except Exception as e:
        logger.error(f"Error in set_custom_x: {e}")

 
async def handle_custom_x(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Triggered by /x1, /x2, etc. 
    Replies to the command, Pins the response, and disables link previews.
    """
    if not update or not update.message or not update.message.text:
        return

    # 1. Extract the command key (e.g., 'x1')
    cmd = update.message.text[1:].split('@')[0].lower()
    chat_id = update.effective_chat.id
    c = get_db_cursor(context)
    
    # 2. Fetch the content from the database
    c.execute("SELECT content FROM custom_commands WHERE chat_id = ? AND cmd = ?", (chat_id, cmd))
    row = c.fetchone()
    
    if row:
        try:
            # 3. Send the message as a REPLY
            sent_message = await update.message.reply_text(
                text=row[0],
                parse_mode=ParseMode.HTML,
                link_preview_options=LinkPreviewOptions(is_disabled=True)
            )
            
            # 4. PIN the message that was just sent
            await context.bot.pin_chat_message(
                chat_id=chat_id,
                message_id=sent_message.message_id
            )
            
        except Exception as e:
            logger.error(f"Error in handle_custom_x (Reply/Pin): {e}") 
 # === DATABASE & STATE HELPERS ===
def migrate_database_schema(c, conn):
    """
    Ensures older databases are updated with new columns as the bot evolves.
    This runs inside each bot's initialization sequence.
    """
    # 1. Add custom Open GIF support
    try:
        c.execute("ALTER TABLE group_gifs ADD COLUMN open_gif_file_id TEXT")
    except sqlite3.OperationalError:
        # Column already exists, skip
        pass

    # 2. Add custom Close Media support
    try:
        c.execute("ALTER TABLE group_gifs ADD COLUMN close_gif_file_id TEXT")
    except sqlite3.OperationalError:
        pass

    # 3. Add custom Tracking Instructions support
    try:
        c.execute("ALTER TABLE group_settings ADD COLUMN tracking_content TEXT")
    except sqlite3.OperationalError:
        pass

    # 4. Add custom Screen Recording (SR) Instructions support
    try:
        c.execute("ALTER TABLE group_settings ADD COLUMN sr_content TEXT")
    except sqlite3.OperationalError:
        # This fixes the 'c' is not defined error you saw
        pass

    # 5. Add Target Chat ID for connected groups if missing
    try:
        c.execute("ALTER TABLE group_connections ADD COLUMN target_chat_id INTEGER")
    except sqlite3.OperationalError:
        pass

    conn.commit()
    logger.info("Database schema migration check completed.")
def load_session_state_from_db(c):
    """Retrieves session phases from the DB on startup."""
    c.execute("SELECT chat_id, phase FROM session_state")
    return {row[0]: row[1] for row in c.fetchall()}
@bot_is_authorized
async def clean_chat(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Usage: /clean 50 (Deletes last 50 messages)"""
    try:
        count = int(context.args[0]) if context.args else 100
    except: count = 100

    chat_id = update.effective_chat.id
    for msg_id in range(update.message.message_id, update.message.message_id - count, -1):
        try: await context.bot.delete_message(chat_id, msg_id)
        except: pass

    confirm = await update.effective_chat.send_message(f"✅ Cleaned {count} messages.")
    context.job_queue.run_once(delete_message_job, 5, data={'chat_id': chat_id, 'message_id': confirm.message_id})
async def global_error_handler(update: object, context: ContextTypes.DEFAULT_TYPE) -> None:
    """Log the error and send a telegram message to notify the developer."""
    logger.error("Exception while handling an update:", exc_info=context.error)

    # Optional: notify the owner of the error
    try:
        if update and hasattr(update, 'effective_message') and update.effective_message:
            await update.effective_message.reply_text("⚠️ An internal error occurred while processing this command.")
    except:
        pass
@bot_is_authorized
async def set_tracking_content(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Sets the tracking instructions while preserving line breaks and spacing.
    """
    raw_text = update.message.text
    # This splits the text into: ['/settracking', 'rest of the message']
    # It only splits on the FIRST space it finds.
    parts = raw_text.split(None, 1)

    if len(parts) < 2:
        await update.message.reply_text(
            "<b>Usage:</b>\n/settracking [Your formatted message with line breaks]",
            parse_mode=ParseMode.HTML
        )
        return

    # This is the message including all original formatting/spacing
    content = parts[1]
    chat_id = get_effective_chat_id(update.effective_chat.id, context)
    c, conn = get_db_cursor(context), get_db_connection(context)

    try:
        c.execute("UPDATE group_settings SET tracking_content = ? WHERE chat_id = ?", (content, chat_id))
        if c.rowcount == 0:
            c.execute("INSERT INTO group_settings (chat_id, tracking_link, tracking_content) VALUES (?, ?, ?)",
                      (chat_id, DEFAULT_TRACKING_LINK, content))
        conn.commit()

        # We reply with the same content to confirm spacing is preserved
        await update.message.reply_text(
            f"✅ <b>Tracking instructions updated with spacing:</b>\n\n{content}",
            parse_mode=ParseMode.HTML
        )
    except Exception as e:
        logger.error(f"Database error in set_tracking_content: {e}")
        await update.message.reply_text("❌ Failed to save. Check logs.")
        
@bot_is_authorized
async def clean_from_here(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Usage: Reply to a specific message with /c
    Deletes every message from that point forward in one go.
    """
    # Safety check for reactions/non-messages
    if not update or not update.message:
        return

    # Check if the user replied to a message
    if not update.message.reply_to_message:
        msg = await update.message.reply_text("⚠️ Please <b>reply</b> to the message where the deletion should start.")
        context.job_queue.run_once(delete_message_job, 5, data={'chat_id': update.effective_chat.id, 'message_id': msg.message_id})
        return

    chat_id = update.effective_chat.id
    start_msg_id = update.message.reply_to_message.message_id
    current_msg_id = update.message.message_id
    
    deleted_count = 0

    # Loop from the replied message ID to the command message ID
    for msg_id in range(start_msg_id, current_msg_id + 1):
        try:
            await context.bot.delete_message(chat_id=chat_id, message_id=msg_id)
            deleted_count += 1
        except RetryAfter as e:
            await asyncio.sleep(e.retry_after)
            try:
                await context.bot.delete_message(chat_id=chat_id, message_id=msg_id)
                deleted_count += 1
            except: pass
        except BadRequest:
            # Skip messages older than 48h or already deleted
            pass

    # Send a temporary confirmation message
    confirm = await context.bot.send_message(
        chat_id=chat_id, 
        text=f"🧹 <b>Bulk Clean Complete</b>\nDeleted {deleted_count} messages."
    )
    # This confirmation deletes itself after 5 seconds
    context.job_queue.run_once(delete_message_job, 5, data={'chat_id': chat_id, 'message_id': confirm.message_id})
@bot_is_authorized
async def find_user_link(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    Command: /lk
    Usage 1: Reply to a user with /lk
    Usage 2: /lk @username or /lk username
    """
    if not update or not update.message:
        return

    eid = get_effective_chat_id(update.effective_chat.id, context)
    c = get_db_cursor(context)
    target_id = None
    display_name = None

    # --- STEP 1: CHECK FOR REPLY ---
    if update.message.reply_to_message:
        target = update.message.reply_to_message.from_user
        target_id = str(target.id)
        display_name = target.full_name

    # --- STEP 2: CHECK FOR USERNAME ARGUMENT ---
    elif context.args:
        query = context.args[0].replace('@', '').lower()
        
        # Search for the Telegram ID associated with this username/name
        # We check both user_history and the current links table
        c.execute("""SELECT telegram_id, full_name FROM user_history 
                     WHERE username = ? OR full_name LIKE ? LIMIT 1""", 
                  (query, f"%{query}%"))
        row = c.fetchone()
        
        if row:
            target_id, display_name = str(row[0]), row[1]
        else:
            # Last ditch effort: search the current session's links table
            c.execute("SELECT telegram_user, telegram_name FROM links WHERE telegram_username = ? LIMIT 1", (query,))
            row_link = c.fetchone()
            if row_link:
                target_id, display_name = str(row_link[0]), row_link[1]

    # --- STEP 3: FETCH THE LINK IF USER WAS FOUND ---
    if target_id:
        c.execute("""SELECT twitter_user, full_link FROM links 
                     WHERE chat_id = ? AND telegram_user = ? 
                     ORDER BY id DESC LIMIT 1""", (eid, target_id))
        link_row = c.fetchone()

        if link_row:
            tw_user, full_url = link_row[0], link_row[1]
            msg = f"🔗 <b>Link for {tg_mention(display_name, target_id)}:</b>\n"
            msg += f"𝕏 <a href='{full_url}'>@{tw_user}</a>"
        else:
            msg = f"⚠️ No link found for {tg_mention(display_name, target_id)} in this session."
    else:
        msg = "⚠️ <b>Usage:</b>\n• Reply to a user with <code>/lk</code>\n• Use <code>/lk @username</code>"

    await update.message.reply_text(
        text=msg,
        parse_mode=ParseMode.HTML,
        link_preview_options=LinkPreviewOptions(is_disabled=True)
    )
# === MAIN RUNNER FUNCTION ===
from telegram.request import HTTPXRequest

def run_single_bot_instance(config: dict):
    """Initializes and runs a single bot in its own Process loop."""
    async def start_async():
        bot_name, bot_token, db_file = config['name'], config['token'], config['db_file']

        conn, c = setup_database(db_file)
        migrate_database_schema(c, conn)
        session_phases = load_session_state_from_db(c)

        # 2. Initialize with increased timeouts
        app = (
            Application.builder()
            .token(bot_token)
            .request(HTTPXRequest(connect_timeout=30, read_timeout=30))
            .build()
        )

        # 3. CRITICAL: Populate bot_data BEFORE calling refresh_bot_schedules
        app.bot_data['db_conn'] = conn
        app.bot_data['db_cursor'] = c
        app.bot_data['session_phases'] = session_phases

        # 4. Now load schedules (this will now find 'db_cursor' successfully)
        class InitContext:
            def __init__(self, a):
                self.application = a
                self.job_queue = a.job_queue

        await refresh_bot_schedules(InitContext(app))

        # 5. Add Handlers (Condensed list - ensure all exist)
        app.add_handler(CommandHandler("open", open_session))
        app.add_handler(CommandHandler("tracking", tracking))
        app.add_handler(CommandHandler("startad", startad))
        app.add_handler(CommandHandler("close", close_session))
        app.add_handler(CommandHandler("l", lock_chat))
        app.add_handler(CommandHandler("users", users))
        app.add_handler(CommandHandler("list", list_users))
        app.add_handler(CommandHandler("link", get_links))
        app.add_handler(CommandHandler("unsafe", unsafe))
        app.add_handler(CommandHandler("multiple_link", multiple_link))
        app.add_handler(CommandHandler("tagall", tag_all_users))
        app.add_handler(CommandHandler("srlist", srlist))
        app.add_handler(CommandHandler("sr", sr))
        app.add_handler(CommandHandler("rsr", rsr))
        app.add_handler(CommandHandler("ad", mark_done))
        app.add_handler(CommandHandler("clean", clean_chat))
        app.add_handler(CommandHandler("set", set_link))
        app.add_handler(CommandHandler("connect", connect_group))
        app.add_handler(CommandHandler("disconnect", disconnect_group))
        app.add_handler(CommandHandler("connection_status", connection_status))
        app.add_handler(CommandHandler("setgif", set_open_gif))
        app.add_handler(CommandHandler("setclosegif", set_close_gif))
        app.add_handler(CommandHandler("save", save_user))
        app.add_handler(CommandHandler("unsave", unsave_user))
        app.add_handler(CommandHandler("p", prohibit_x))
        app.add_handler(CommandHandler("up", unprohibit_x))
        app.add_handler(CommandHandler("m", mute_user))
        app.add_handler(CommandHandler("un", unmute_user))
        app.add_handler(CommandHandler("b", ban_user))
        app.add_handler(CommandHandler("ub", unban_user))
        app.add_handler(CommandHandler("setrules", set_rules))
        app.add_handler(CommandHandler("rules", show_rules))
        app.add_handler(CommandHandler("time", set_session_time))
        app.add_handler(CommandHandler("tlist", list_schedules))
        app.add_handler(CommandHandler("ctime", cancel_session))
        app.add_handler(CommandHandler("muteall", muteall))
        app.add_handler(CommandHandler("usf", manual_add_to_unsafe))
        app.add_handler(CommandHandler("unsafepin", unsafe_pin))
        app.add_handler(CommandHandler("c", clean_from_here))
        app.add_handler(CommandHandler("setsr", set_sr_content))
        app.add_handler(CommandHandler("track", track_command))
        app.add_handler(CommandHandler("lk", find_user_link))
        # Automation control handlers
        app.add_handler(CommandHandler("automation", status_automation, filters=filters.Regex(r'^/automation$')))
        app.add_handler(CommandHandler("automation", enable_automation, filters=filters.Regex(r'^/automation\s+on$')))
        app.add_handler(CommandHandler("automation", disable_automation, filters=filters.Regex(r'^/automation\s+off$')))

        # Tracker & Global Handlers (Always at the bottom)
        app.add_handler(CommandHandler("settracking", set_tracking_content))
        app.add_handler(MessageHandler(filters.Regex(r'^/setx\d+'), set_custom_x))
        app.add_handler(MessageHandler(filters.Regex(r'^/x\d+'), handle_custom_x))
        app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, track_message))
        app.add_handler(MessageHandler(filters.VIDEO | filters.ANIMATION, handle_media_completion))
        app.add_handler(ChatMemberHandler(handle_chat_member_update, ChatMemberHandler.CHAT_MEMBER))
        app.add_error_handler(global_error_handler)

        # 6. Start Polling
        logger.info(f"Bot '{bot_name}' is now online.")
        async with app:
            await app.initialize()
            await app.start()
            await app.updater.start_polling(drop_pending_updates=False)
            await asyncio.Event().wait()

    try:
        asyncio.run(start_async())
    except KeyboardInterrupt: pass
    except Exception as e:
        logger.error(f"Fatal error in bot process: {e}")
        traceback.print_exc()

def main():
    if not BOT_CONFIGS:
        logger.error("No bots found in .env. Exiting.")
        return

    processes = []
    for config in BOT_CONFIGS:
        p = multiprocessing.Process(target=run_single_bot_instance, args=(config,), name=config['name'])
        p.start()
        processes.append(p)

    for p in processes:
        p.join()

if __name__ == "__main__":
    main()