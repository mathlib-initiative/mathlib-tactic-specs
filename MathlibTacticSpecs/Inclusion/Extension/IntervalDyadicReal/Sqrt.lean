import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Basic
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Dyadic
import MathlibTacticSpecs.Inclusion.Spec

/-!
# The square root of a dyadic interval is optimal up to its precision
-/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- The two roundings of the square root of one point are at most one step apart. -/
theorem upperSqrt_le_lowerSqrt_add (d : Dyadic) (prec : ℕ) :
    (upperSqrt d prec).toReal ≤ (lowerSqrt d prec).toReal + (2 ^ prec : ℝ)⁻¹ := by
  have hn := Nat.ceil_le_floor_add_one (d <<< (2 * prec)).toRat
  dsimp only [upperSqrt, lowerSqrt]
  rw [← one_div]
  split_ifs with h <;>
    rw [Dyadic.toReal_ofIntWithPrec_nat, Dyadic.toReal_ofIntWithPrec_nat, ← add_div] <;> gcongr
  · exact_mod_cast (Nat.sqrt_le_sqrt hn).trans (Nat.sqrt_succ_le_succ_sqrt _)
  · exact_mod_cast Nat.succ_le_succ
      (Nat.le_sqrt'.mpr (Nat.lt_succ_iff.mp ((not_le.mp h).trans_le hn)))

/-- `sqrt` is optimal up to `2 ^ (-prec)` on every nonempty interval. -/
theorem sqrt_isOptimalUpToPrecOn : IsOptimalUpToPrecOn sqrt Real.sqrt Set.univ := by
  rintro ⟨il, iu⟩ prec ⟨x₀, hx₀⟩ -
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · cases il with
    | bot =>
      -- The result's lower endpoint is `0`, the square root of any nonpositive point.
      have hc : (0 : Dyadic).toReal < c - (2 ^ prec)⁻¹ := WithBot.coe_lt_coe.mp hc
      refine ⟨_, ⟨min x₀ 0, ⟨bot_le, (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans hx₀.2⟩, rfl⟩,
        ?_⟩
      rw [Real.sqrt_eq_zero_of_nonpos (min_le_right _ _), ← Dyadic.toReal_zero]
      exact hc.trans_le (sub_le_self c (by positivity))
    | coe a =>
      have hc : (lowerSqrt a prec).toReal < c - (2 ^ prec)⁻¹ := WithBot.coe_lt_coe.mp hc
      have ha : √a.toReal ≤ (lowerSqrt a prec).toReal + (2 ^ prec)⁻¹ :=
        (le_upperSqrt le_rfl).trans (upperSqrt_le_lowerSqrt_add a prec)
      exact ⟨_, ⟨a.toReal, toReal_lb_mem hx₀ rfl, rfl⟩, by linarith⟩
  · cases iu with
    | top =>
      -- The interval is unbounded above, and so is the square root on it.
      obtain ⟨x, hcx, hx⟩ := ((Real.tendsto_sqrt_atTop.eventually_gt_atTop c).and
        (Filter.eventually_ge_atTop x₀)).exists
      exact ⟨_, ⟨x, ⟨hx₀.1.trans (WithBot.coe_le_coe.mpr hx), le_top⟩, rfl⟩, hcx⟩
    | coe b =>
      have hc : c + (2 ^ prec)⁻¹ < (upperSqrt b prec).toReal := WithTop.coe_lt_coe.mp hc
      have hb : (upperSqrt b prec).toReal ≤ √b.toReal + (2 ^ prec)⁻¹ :=
        (upperSqrt_le_lowerSqrt_add b prec).trans (add_le_add_left (lowerSqrt_le le_rfl) _)
      exact ⟨_, ⟨b.toReal, toReal_ub_mem hx₀ rfl, rfl⟩, by linarith⟩

end Inclusion.IntervalDyadicReal
