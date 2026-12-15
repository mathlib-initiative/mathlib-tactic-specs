import Mathlib
import MathlibTacticSpecs.Inclusion.Spec

/-!
# Every precision extension of `dyadic_interval` has a spec

Warns about each extension of the `interval_dyadic_real` family that takes `prec` and that no
field of `Inclusion.IntervalDyadicReal.Spec` covers. It imports all of Mathlib, so that it sees
extensions added in new files. CI runs it with `lake lean`, outside the main library, whose build
fails on any warning.

An extension registered by `@[inclusion_op]` from a theorem `f x ∈ op I prec` is covered when the
statement of some field mentions both `f` and `op`. An extension written as meta code
(`@[inclusion_ext]`) has no such statement and is not checked.
-/

open Lean Meta Inclusion

#eval show MetaM Unit from do
  let env ← getEnv
  let fields ← forallTelescope (← getConstInfo ``IntervalDyadicReal.Spec.mk).type fun xs _ ↦
    xs.mapM fun x ↦ return (← inferType x).getUsedConstantsAsSet
  let family ← getInclusionFamily `interval_dyadic_real
  let mut checked : Nat := 0
  let mut missing : Nat := 0
  for ext in (family.inclusionExt.getState env).tree.values do
    let some (.thmInfo thm) := env.find? ext.userName | continue
    unless thm.type.getForallBinderNames.contains `prec do continue
    let some (e, s, _) := toSetMem? thm.type.getForallBody | continue
    let f := e.getAppFn.constName
    let op := s.getAppFn.constName
    checked := checked + 1
    unless fields.any fun cs ↦ cs.contains f && cs.contains op do
      missing := missing + 1
      logWarning m!"`{ext.userName}` encloses `{f}` by `{op}`, and no field of `Spec` states \
        its precision"
  logInfo m!"Checked the {checked} extensions that take `prec`, and found {missing} without a spec."
