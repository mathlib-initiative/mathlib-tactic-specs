import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Basic

/-! # Lemmas on dyadic intervals used by the specifications -/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- A finite lower endpoint of a nonempty interval is a point of it. -/
theorem toReal_lb_mem {I : Interval Dyadic} {x : ℝ} (hx : x ∈ I) {l : Dyadic} (hl : I.lb = l) :
    l.toReal ∈ I := by
  grind [WithBot.coe_inj]

/-- A finite upper endpoint of a nonempty interval is a point of it. -/
theorem toReal_ub_mem {I : Interval Dyadic} {x : ℝ} (hx : x ∈ I) {u : Dyadic} (hu : I.ub = u) :
    u.toReal ∈ I := by
  grind [WithTop.coe_inj]

end Inclusion.IntervalDyadicReal
