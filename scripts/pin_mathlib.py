"""Pin CI to a commit of Mathlib's master without running `lake update`.

`lake update` ignores the local package overrides. It would download Mathlib and its build cache
into this folder, and rewrite the linked `lean-toolchain`. This script writes `lake-manifest.json`
from the Mathlib checkout beside this project instead.

    python scripts/pin_mathlib.py [commit] [path-to-mathlib4]    (defaults: master, ../mathlib4)

The commit must be on Mathlib's master, where CI can fetch it and its build cache.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
commit = sys.argv[1] if len(sys.argv) > 1 else "master"
mathlib = root / (sys.argv[2] if len(sys.argv) > 2 else "../mathlib4")


def git(*args):
    return subprocess.run(["git", "-C", str(mathlib), *args], check=True, capture_output=True,
                          text=True, encoding="utf-8").stdout


sha = git("rev-parse", "--verify", commit + "^{commit}").strip()
theirs = json.loads(git("show", sha + ":lake-manifest.json"))
config_file = git("ls-tree", "--name-only", sha, "lakefile.lean", "lakefile.toml").split()[0]

name = re.search(r'^name\s*=\s*"([^"]+)"', (root / "lakefile.toml").read_text(encoding="utf-8"),
                 re.M).group(1)
if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
    name = f"«{name}»"

packages = [{"url": "https://github.com/leanprover-community/mathlib4", "type": "git",
             "subDir": None, "scope": "leanprover-community", "rev": sha, "name": "mathlib",
             "manifestFile": "lake-manifest.json", "inputRev": "master", "inherited": False,
             "configFile": config_file}]
packages += [dict(p, inherited=True) for p in theirs["packages"]]
manifest = {"version": theirs["version"], "packagesDir": ".lake/packages", "packages": packages,
            "name": name, "lakeDir": ".lake"}
(root / "lake-manifest.json").write_text(json.dumps(manifest, indent=1, ensure_ascii=False) + "\n",
                                         encoding="utf-8", newline="\n")

print(f"mathlib pinned to {sha}")
print(git("log", "-1", "--format=%cd  %s", sha).strip())
