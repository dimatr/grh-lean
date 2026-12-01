"""Exact Playground token counter, copied from Osgood001/riemann-hypothesis
scripts/pr_lightweight_checks.py (commit 535c9103a): TOKEN_RE, comment stripping, import-line removal."""
from __future__ import annotations
import re
import subprocess
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Iterable

# Exact normalized tokenizer matching Playground verifier / ops/rh-board/board_data.py
TOKEN_RE = re.compile(
    r'"(?:\\.|[^"\\])*"'
    r"|'(?:\\.|[^'\\])'"
    r"|[0-9]+(?:\.[0-9]+)?"
    r"|(?:<;>|:=|=>|->|\.\.\.|\.\.|::|<=|>=|!=|&&|\|\||[→↔≤≥≠⊢⟨⟩∀∃λ↦∧∨¬∈∉⊆∪∩∑∏∫‖⁻¹])"
    r"|[A-Za-z_\u00c0-\u024f\u0370-\u03ff\u1d00-\u1fff\u2100-\u214f\U0001d400-\U0001d7ff]"
    r"[A-Za-z0-9_'₀-₉⁰-⁹\u00c0-\u024f\u0370-\u03ff\u1d00-\u1fff\u2100-\u214f\U0001d400-\U0001d7ff]*"
    r"|[^\s]"
)

_OUTER_SCAN_RE = re.compile(r'"(?:\\[\s\S]|[^"\\])*(?:"|\\?$)|/-|--[^\n]*')
_INNER_SCAN_RE = re.compile(r'/-|-/')
_IMPORT_LINE_RE = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+')

# Identifier-bounded hazard regexes applied after stripping comments & masking string literals
_SORRY_RE = re.compile(r"(?<![A-Za-z0-9_'])sorry(?![A-Za-z0-9_'])")
_ADMIT_RE = re.compile(r"(?<![A-Za-z0-9_'])admit(?![A-Za-z0-9_'])")
_SORRY_AX_RE = re.compile(r"(?<![A-Za-z0-9_'])sorryAx(?![A-Za-z0-9_'])")
_AXIOM_DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|local|noncomputable|unsafe)\s+)*axiom\s+([A-Za-z_][A-Za-z0-9_.']*)",
    flags=re.MULTILINE,
)


def strip_lean_comments(code: str, *, mask_strings: bool = False) -> str:
    """Strip Lean 4 line (`--`) and nested block (`/- ... -/`) comments.

    Preserves newline counts so line numbers remain accurate for diagnostics.
    When `mask_strings=True`, string literals are replaced with newline-preserving
    spaces so hazard regexes do not false-positive on string contents.
    """
    out: list[str] = []
    pos = 0
    n = len(code)
    depth = 0
    while pos < n:
        if depth == 0:
            m = _OUTER_SCAN_RE.search(code, pos)
            if not m:
                out.append(code[pos:])
                break
            if m.start() > pos:
                out.append(code[pos:m.start()])
            tok = m.group(0)
            if tok == "/-":
                depth = 1
            elif tok.startswith('"'):
                if mask_strings:
                    out.append("\n" * tok.count("\n"))
                else:
                    out.append(tok)
            # Single-line `--` comment is dropped (its trailing \n is not matched)
            pos = m.end()
        else:
            m = _INNER_SCAN_RE.search(code, pos)
            if not m:
                if pos < n:
                    out.append("\n" * code.count("\n", pos))
                break
            if m.start() > pos:
                out.append("\n" * code.count("\n", pos, m.start()))
            depth += 1 if m.group(0) == "/-" else -1
            pos = m.end()
    return "".join(out)


def count_normalized_tokens(code: str) -> int:
    """Count normalized Lean 4 tokens matching Playground's anti-golf TOKEN_RE."""
    clean = strip_lean_comments(code or "", mask_strings=False)
    body_lines = [ln for ln in clean.splitlines() if not _IMPORT_LINE_RE.match(ln)]
    return len(TOKEN_RE.findall("\n".join(body_lines)))


