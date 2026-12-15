"""Summarise a failed `lake build` by the files that fail and the files that their failure blocks.

    lake build --wfail 2>&1 | python scripts/report_build.py

Writes the summary to `$GITHUB_STEP_SUMMARY` (to standard output when that is unset), and prints a
GitHub annotation with the first message of each failing file, which shows it on the page of the
run.
"""
import json
import os
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
log = sys.stdin.read()

# Lake lists the targets that logged failures. A file whose import failed logs nothing.
tail = log.partition("Some required targets logged failures:\n")[2]
failed = {line[2:].split(":")[0] for line in tail.splitlines() if line.startswith("- ")}

files = {".".join(p.relative_to(root).with_suffix("").parts): p.relative_to(root).as_posix()
         for p in (root / "MathlibTacticSpecs").rglob("*.lean")}
imports = {mod: set(re.findall(r"^import (\S+)", (root / f).read_text(encoding="utf-8"), re.M))
           for mod, f in files.items()}
blocked = set()
while new := {mod for mod in files.keys() - failed - blocked if imports[mod] & (failed | blocked)}:
    blocked |= new

# Lake prints a message as `error: <file>:<line>:<column>: <text>`, the text running on until the
# next line that Lake prints itself. GitHub shows ten annotations of each level per step, so each
# file gets one of each level.
first = {}
record = None
for line in log.splitlines():
    if m := re.match(r"(error|warning): (\S+\.lean):(\d+):(\d+): (.*)", line):
        record = [m[1], int(m[3]), int(m[4]), m[5]]
        first.setdefault((m[2], m[1]), record)
    elif re.match(r"(error|warning|info|trace): |[✔✖⚠ℹ⊘] \[|Some required targets", line):
        record = None
    elif record:
        record[3] += "\n" + line
for (path, _), (level, line, col, text) in first.items():
    text = text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    print(f"::{level} file={path},line={line},col={col + 1}::{text}")

manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
rev = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
summary = [f"### Proofs checked against Mathlib "
           f"[`{rev[:10]}`](https://github.com/leanprover-community/mathlib4/commit/{rev})", ""]
if not failed:
    summary.append("No target failed when the build was repeated. See the log of the failed step.")
summary += [f"- `{files.get(mod, mod)}` fails" for mod in sorted(failed)]
if blocked:
    summary += ["", "Not checked, since an import fails:", ""]
    summary += [f"- `{files[mod]}`" for mod in sorted(blocked)]

text = "\n".join(summary) + "\n"
if out := os.environ.get("GITHUB_STEP_SUMMARY"):
    with open(out, "a", encoding="utf-8") as f:
        f.write(text)
else:
    print(text, end="")
