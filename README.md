# mathlib-tactic-specs

An experiment for proofs about Mathlib tactics that Mathlib itself does not carry.

A tactic in Mathlib usually only comes with the lemmas that its proof terms are built from but nothing
more. Other properties of the tactic stay (correctly) unproved there, since nothing in 
Mathlib depends on them. Two examples are the conditions under which a tactic succeeds (some tactics
always succeed on the goals they are meant for, but proving that is nontrivial) and further properties
of its output (e.g. how tight the enclosures of the interval arithmetic extensions are). This repository
states and proves such properties.

`MathlibTacticSpecs.lean` holds one `import` line per file and nothing else. CI checks that, fails
on any warning (a `sorry` is one), and audits the axioms of everything the root module imports.

## AI disclosure and positioning

This library is written and intended to be maintained mostly by LLMs (which is also part of the
reason for this to stay downstream).

The proofs here intend to follow each tactic's implementation closely, so they are long and 
they break when that implementation changes. AI agents repair them when a new Mathlib commit 
breaks any of them.

The `Spec.lean` under each tactic family's folder is maintained by human and states the intended
specification, plus some long term design intention that are not obvious from the code itself.
The other proof files are mostly not reviewed by human.

## Building

CI builds against the Mathlib commit pinned in `lake-manifest.json`.

A local build reuses the Mathlib checkout in `../mathlib4` instead of downloading a second copy.
Run `python scripts/use_local_mathlib.py` once after cloning. A local build then checks the proofs
against whatever that checkout has checked out, and rebuilds Mathlib there when its build is out
of date.

Do not run `lake update` here since it would download Mathlib into this folder. Move the pin with
`python scripts/pin_mathlib.py [commit]`.
