#!/usr/bin/env python3
"""Compare the TeX in a pushed commit with GitHub's Markdown rendering.

Run python3 scripts/check_markdown_math.py [REV] with gh authenticated.
Reads the commit, not working files. Only GET requests are made. The HTML
precedes client-side math layout, so also review the changed pages in Preview.
"""

import argparse
import difflib
import html
import re
import subprocess
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]

# The repository uses one-line dollar math, protected inline math and math fences.
# Match code spans before examining their contents for dollar signs.
SPANS = re.compile(
    r"(?P<code>`+).*?(?P=code)"
    r"|\$`(?P<protected>[^`\n]+)`\$"
    r"|\$\$(?P<display>[^$\n]+)\$\$"
    r"|(?<!\\)\$(?P<inline>[^$\n]+)\$"
)
FENCE = re.compile(r"^\s*(`{3,}|~{3,})(.*)$")
RENDERER = re.compile(r"<math-renderer\b[^>]*>(.*?)</math-renderer>", re.S)


def source_math(text):
    """Yield (line number, display mode, TeX) in document order."""
    fence = None
    for line, s in enumerate(text.splitlines(), 1):
        marker = FENCE.match(s)
        if fence:
            if marker and marker[1].startswith(fence) and not marker[2].strip():
                if is_math:
                    yield start, True, "\n".join(body).strip()
                fence = None
            elif is_math:
                body.append(s)
        elif marker:
            fence, info = marker.groups()
            is_math = info.strip() == "math"
            start, body = line, []
        else:
            for m in SPANS.finditer(s):
                if m.lastgroup != "code":
                    yield line, m.lastgroup == "display", m[m.lastgroup].strip()
    if fence and is_math:
        raise ValueError(f"Unclosed math block at line {start}")


def github_math(document):
    """Decode the HTML and the entity escapes in GitHub's math payloads."""
    for body in RENDERER.findall(document):
        text = html.unescape(html.unescape(body)).strip()
        display = text.startswith("$$")
        n = 2 if display else 1
        yield display, text[n:-n].strip()


def compare(path, source, document):
    want = [(display, tex) for _, display, tex in source]
    got = list(github_math(document))
    errors = []
    for line, _, tex in source:
        if re.search(r"\\operatorname\b", tex):
            errors.append(f"{path}:{line} GitHub rejects \\operatorname")
        # GitHub turns a tag into a MathML mlabeledtr element. Chrome does not lay
        # it out and shows the formula as a column one character wide.
        if re.search(r"\\tag\b", tex):
            errors.append(f"{path}:{line} Chrome cannot lay out \\tag, write \\qquad\\text{{(1)}}")
        # A tag-like sequence can reach the renderer intact and then be truncated.
        if re.search(r"<[A-Za-z]", tex):
            errors.append(f"{path}:{line} use spaces around < in inequalities")
    matcher = difflib.SequenceMatcher(None, want, got, autojunk=False)
    for kind, i, j, k, end in matcher.get_opcodes():
        if kind == "equal":
            continue
        line = source[min(i, len(source) - 1)][0]
        errors.append(f"{path}:{line} expected {want[i:j]!r}, GitHub returned {got[k:end]!r}")
    return errors


def run(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", nargs="?", default="HEAD")
    args = parser.parse_args()
    commit = run("git", "rev-parse", "--verify", "--end-of-options", args.revision + "^{commit}").strip()
    paths = run("git", "ls-tree", "-rz", "--name-only", commit).split("\0")
    total = files = 0
    problems = []
    for path in paths:
        if not path.endswith(".md"):
            continue
        source = list(source_math(run("git", "show", f"{commit}:{path}")))
        if not source:
            continue
        endpoint = f"repos/{{owner}}/{{repo}}/contents/{quote(path)}?ref={commit}"
        document = run("gh", "api", "-H", "Accept: application/vnd.github.html+json", endpoint)
        problems.extend(compare(path, source, document))
        total += len(source)
        files += 1
    print(f"{commit[:12]} checked {total} expressions in {files} files")
    if problems:
        raise SystemExit("\n".join(problems))
    if not total:
        raise SystemExit("No Markdown math found. Check the revision and source delimiters.")


if __name__ == "__main__":
    main()
