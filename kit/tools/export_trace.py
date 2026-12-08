#!/usr/bin/env python3
"""Convert a claude.ai data export into the Playground's conversation-record trace (format 2).

    python3 export_trace.py <conversations.json | export.zip> --list
    python3 export_trace.py <conversations.json | export.zip> --match "grh" -o kit/trace.jsonl

Format 2 (accepted by `playground submit --trace`): one {"role": ..., "content": ...} object per
line, roles system / user / assistant / tool. This is a faithful re-serialisation of the real
conversation: messages are copied in order, tool calls and tool results become text of the
assistant / tool turns. Nothing is added, summarised or invented.
Check the output with:  playground trace validate --trace kit/trace.jsonl

--until TEXT  end the trace with the first assistant message containing TEXT (the one reporting the
              result); everything after it is left out, nothing before it is dropped. If TEXT is
              not found the script stops instead of writing the whole conversation.
--redact      mask private details in place, without rewriting anything else: every http(s) URL,
              e-mail addresses, IPv4/IPv6 addresses, absolute paths (the file name stays), whole
              paths of .md files, token-like strings, GitHub owner/repo names, NumberTheoryGym.
--mask TEXT   mask TEXT as well (repeatable), e.g. your name.
"""
import argparse, json, pathlib, re, sys, zipfile

REDACT = [
    (re.compile(r"https?://[^\s<>\"'`)\]]+"), "<url>"),
    (re.compile(r"[\w.+-]+@[\w-]+\.[\w.]+"), "<email>"),
    (re.compile(r"\b(?:\d{1,3}\.){3}\d{1,3}\b"), "<ip>"),
    (re.compile(r"\b(?:[0-9a-fA-F]{1,4}:){4,7}[0-9a-fA-F]{1,4}\b"), "<ip>"),
    (re.compile(r"(?:~|/(?:storage|home|root|mnt|tmp|Users|media|opt|data|srv|var))(?:/[^\s/\"'`)\]]+)*\.md\b"), "<file>.md"),
    (re.compile(r"(?:~|/(?:storage|home|root|mnt|tmp|Users|media|opt|data|srv|var))(?:/[^\s/\"'`)\]]+)*/(?=[^\s/]*)"), "<dir>/"),
    (re.compile(r"[A-Za-z]:\\(?:[^\s\\\"'`]+\\)+"), lambda m: "<dir>\\"),
    (re.compile(r"\b(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|sk-[A-Za-z0-9_-]{20,}|[A-Za-z0-9_-]{40,})\b"), "<token>"),
    (re.compile(r"\b(?:dimatr|lsernau|Osgood001)/[\w.-]+"), "<repo>"),
    (re.compile(r"\b(?:dimatr|lsernau|NumberTheoryGym|kb_research)\b"), "<name>"),
]


def redact_only(text, extra):
    for m in extra:
        text = re.sub(re.escape(m), "<masked>", text, flags=re.I)
    return text


def redact(text, extra):
    for rx, rep in REDACT:
        text = rx.sub(rep, text)
    for m in extra:
        text = re.sub(re.escape(m), "<masked>", text, flags=re.I)
    return text


def load(path: pathlib.Path):
    if path.suffix == ".zip":
        with zipfile.ZipFile(path) as z:
            name = next(n for n in z.namelist() if n.endswith("conversations.json"))
            return json.loads(z.read(name))
    return json.loads(path.read_text())


def blocks_to_text(m):
    """(role, text) pairs for one exported message, splitting out tool results"""
    out, own = [], []
    content = m.get("content") or []
    if not content and m.get("text"):
        content = [{"type": "text", "text": m["text"]}]
    for b in content:
        t = b.get("type")
        if t == "text" and b.get("text"):
            own.append(b["text"])
        elif t in ("thinking",):
            continue                         # private reasoning is not part of the record
        elif t == "tool_use":
            own.append(f"[tool call {b.get('name')}] " + json.dumps(b.get("input"), ensure_ascii=False))
        elif t == "tool_result":
            parts = b.get("content")
            if isinstance(parts, list):
                parts = "\n".join(p.get("text", "") for p in parts if isinstance(p, dict))
            out.append(("tool", f"[tool result{' ' + str(b.get('name')) if b.get('name') else ''}] {parts or ''}"))
    role = "user" if m.get("sender") in ("human", "user") else "assistant"
    if own:
        out.insert(0, (role, "\n".join(own)))
    return out


ap = argparse.ArgumentParser()
ap.add_argument("export", type=pathlib.Path)
ap.add_argument("--list", action="store_true")
ap.add_argument("--match", help="substring of the conversation name, or its uuid")
ap.add_argument("-o", "--out", type=pathlib.Path, default=pathlib.Path("trace.jsonl"))
ap.add_argument("--until", help="end with the first assistant message containing this text")
ap.add_argument("--redact", action="store_true")
ap.add_argument("--mask", action="append", default=[])
a = ap.parse_args()

convs = load(a.export)
if a.list or not a.match:
    for c in convs:
        print(f"{c.get('uuid')}  {len(c.get('chat_messages', [])):5d} msgs  {c.get('updated_at', '')[:16]}  {c.get('name')}")
    sys.exit(0)
hits = [c for c in convs if a.match == c.get("uuid") or a.match.lower() in (c.get("name") or "").lower()]
if len(hits) != 1:
    sys.exit(f"{len(hits)} conversations match {a.match!r}; use --list and pass the uuid")
c = hits[0]
recs = []
for m in c.get("chat_messages", []):
    recs += blocks_to_text(m)
if a.until:
    k = next((i for i, (r, t) in enumerate(recs) if r == "assistant" and a.until in t), None)
    if k is None:
        sys.exit(f"--until: no assistant message contains {a.until!r}; nothing written")
    recs = recs[:k + 1]
with a.out.open("w", encoding="utf-8") as fh:
    for role, text in recs:
        if a.redact or a.mask:
            text = redact(text, a.mask) if a.redact else redact_only(text, a.mask)
        fh.write(json.dumps({"role": role, "content": text}, ensure_ascii=False) + "\n")
print(f"{a.out}: {len(recs)} records from '{c.get('name')}' ({c.get('uuid')})"
      + (f", ending at {a.until!r}" if a.until else "") + (", redacted" if a.redact else ""))
