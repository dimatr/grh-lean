#!/usr/bin/env python3
"""Convert a claude.ai data export into the Playground's conversation-record trace (format 2).

    python3 export_trace.py <conversations.json | export.zip> --list
    python3 export_trace.py <conversations.json | export.zip> --match "grh" -o kit/trace.jsonl

Format 2 (accepted by `playground submit --trace`): one {"role": ..., "content": ...} object per
line, roles system / user / assistant / tool. This is a faithful re-serialisation of the real
conversation: messages are copied in order, tool calls and tool results become text of the
assistant / tool turns. Nothing is added, summarised or invented.
Check the output with:  playground trace validate --trace kit/trace.jsonl
"""
import argparse, json, pathlib, sys, zipfile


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
n = 0
with a.out.open("w") as fh:
    for m in c.get("chat_messages", []):
        for role, text in blocks_to_text(m):
            fh.write(json.dumps({"role": role, "content": text}, ensure_ascii=False) + "\n"); n += 1
print(f"{a.out}: {n} records from '{c.get('name')}' ({c.get('uuid')})")
