"""Build this project against the Mathlib checkout beside it, without a second copy of Mathlib.

Writes `.lake/package-overrides.json`, which redirects `mathlib` and each of its dependencies to
the checkout, and links `lean-toolchain` to the checkout's file. Run it once after cloning, and
again when Mathlib's list of dependencies changes.

    python scripts/use_local_mathlib.py [path-to-mathlib4]    (default: ../mathlib4)
"""
import json
import os
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
rel = Path(sys.argv[1] if len(sys.argv) > 1 else "../mathlib4")
mathlib = root / rel
manifest = json.loads((mathlib / "lake-manifest.json").read_text(encoding="utf-8"))


def entry(name, scope, directory, inherited, config_file, manifest_file):
    return {"type": "path", "name": name, "scope": scope, "dir": directory.as_posix(),
            "inherited": inherited, "configFile": config_file, "manifestFile": manifest_file}


config_file = "lakefile.lean" if (mathlib / "lakefile.lean").exists() else "lakefile.toml"
entries = [entry("mathlib", "leanprover-community", rel, False, config_file, "lake-manifest.json")]
for p in manifest["packages"]:
    entries.append(entry(p["name"], p["scope"], rel / manifest["packagesDir"] / p["name"], True,
                         p["configFile"], p["manifestFile"]))

# A copy of the toolchain file would go stale, and Lake run under another toolchain rebuilds
# Mathlib inside the checkout. The link comes first, so that a failure here (Windows needs
# Developer Mode or an elevated shell for it) leaves no redirection behind.
link = root / "lean-toolchain"
if link.is_symlink() or link.exists():
    link.unlink()
os.symlink(rel / "lean-toolchain", link)

overrides = root / ".lake" / "package-overrides.json"
overrides.parent.mkdir(exist_ok=True)
overrides.write_text(json.dumps({"schemaVersion": "1.3.0", "packages": entries}, indent=1) + "\n",
                     encoding="utf-8", newline="\n")

print(f"{len(entries)} packages redirected to {mathlib.resolve()}")
print(f"lean-toolchain -> {rel / 'lean-toolchain'}: {link.read_text(encoding='utf-8').strip()}")
