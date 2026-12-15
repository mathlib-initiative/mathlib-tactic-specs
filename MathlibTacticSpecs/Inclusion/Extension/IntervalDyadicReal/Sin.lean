import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Pi

/-!
# The sine of a dyadic interval is optimal up to its precision
-/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- `sin` is optimal up to `2 ^ (-prec)` on every nonempty interval. -/
theorem sin_isOptimalUpToPrec : IsOptimalUpToPrec sin Real.sin := by
  rintro I prec ⟨x₀, hx₀⟩ -
  unfold sin
  split
  next h =>
    refine Interval.isOptimalUpTo_of_forall_exists_abs_sub_le hx₀
      fun t ht ↦ ⟨Real.sin t, ⟨t, ht, rfl⟩, ?_⟩
    obtain ⟨h₁, h₂⟩ := (Interval.mem_map_iff _).1 ht
    obtain rfl : t = 0 := le_antisymm (by simpa using h₂ 0 h.2) (by simpa using h₁ 0 h.1)
    simp
  next =>
    -- Half of the error comes from `π / 2`, half from `cos`, which is 1-Lipschitz.
    have hcos := cos_isOptimalUpToPrec ((piDivTwo (prec + 1)).sub I) (prec + 1)
      ⟨_, sub_mem (piDivTwo_mem (prec + 1)) hx₀⟩ (Set.subset_univ _)
    have hε : (2 ^ prec : ℝ)⁻¹ = (2 ^ (prec + 1))⁻¹ + (2 ^ (prec + 1))⁻¹ := by ring
    rw [hε]
    refine hcos.congr_of_forall_exists_abs_sub_le ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨p, hp, x, hx, rfl⟩ := exists_sub_eq_of_mem_sub (piDivTwo_mem (prec + 1)) hx₀ ht
    have hpπ : |p - Real.pi / 2| ≤ (2 ^ (prec + 1))⁻¹ := by
      obtain ⟨l, u, hP, hl, hu⟩ := (piDivTwo_isOptimalUpTo (prec + 1)).exists_eq_Icc
      rw [hP] at hp
      obtain ⟨hlp, hpu⟩ := (mem_mk_coe p l u).mp hp
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨Real.sin x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← Real.cos_pi_div_two_sub]
    exact (Real.abs_cos_sub_cos_le _ _).trans (by rwa [sub_sub_sub_cancel_right])

end Inclusion.IntervalDyadicReal
