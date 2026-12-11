import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt

/-!
# Specification of the `dyadic_interval` operations

Each interval arithmetic extension takes a precision `prec` and should return an enclosure that
is at most `2 ^ (-prec)` wider at each end than the range of the actual function applied to the
dyadic interval it receives. Unbounded endpoints have to stay unbounded.

Note that the above should not be read as 'a call to `dyadic_interval` guarantees `prec`-bits of
precision. Instead, each proven spec only guarantees that the corresponding 'atomic' extension
of the tactic is at most `2 ^ (-prec)` wider; nested calls will therefore require a higher `prec`
argument for the resulting interval to be precise up to the desired number of bits.

-/

namespace Inclusion

/-- `E` is an optimal enclosure of `s` up to `ε`. Raising its lower endpoint past `lb + ε` loses a
value of `s`, and so does lowering its upper endpoint past `ub - ε`. An infinite endpoint is
therefore optimal only when `s` is unbounded on that side. -/
structure Interval.IsOptimalUpTo (E : Interval ℝ) (s : Set ℝ) (ε : ℝ) : Prop where
  lb ⦃c : ℝ⦄ (hc : E.lb < ↑(c - ε)) : ∃ y ∈ s, y < c
  ub ⦃c : ℝ⦄ (hc : ↑(c + ε) < E.ub) : ∃ y ∈ s, c < y

namespace IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- The enclosure `op I prec` of the values of `f` on `I` is optimal up to `2 ^ (-prec)`, for every
nonempty interval `I` inside `D`. -/
def IsOptimalUpToPrecOn (op : Interval Dyadic → ℕ → Interval Dyadic) (f : ℝ → ℝ) (D : Set ℝ) :
    Prop :=
  ∀ I prec, (ToSet.toSet I : Set ℝ).Nonempty → ToSet.toSet I ⊆ D →
    ((op I prec).map Dyadic.toReal).IsOptimalUpTo (f '' ToSet.toSet I) (2 ^ prec)⁻¹

/-- What is claimed about the family, one field per operation. -/
structure Spec : Prop where
  sqrt : IsOptimalUpToPrecOn sqrt Real.sqrt Set.univ

end IntervalDyadicReal

end Inclusion
