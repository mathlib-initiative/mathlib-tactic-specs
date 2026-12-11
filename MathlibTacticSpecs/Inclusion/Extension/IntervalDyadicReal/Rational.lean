import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import MathlibTacticSpecs.Inclusion.Extension.Interval.Basic
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Basic
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Dyadic

/-!
# The enclosures of rational numbers are optimal up to their precision
-/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- The endpoints of `rat x prec` are finite and less than `2 ^ (-prec)` away from `x`. -/
theorem exists_rat_eq_Icc (x : ℚ) (prec : ℕ) :
    ∃ l u : Dyadic, rat x prec = Interval.Icc l u ∧
      (x : ℝ) < l.toReal + (2 ^ prec : ℝ)⁻¹ ∧ u.toReal - (2 ^ prec : ℝ)⁻¹ < x := by
  have hl : (x.toDyadic prec).toReal ≤ x := Rat.cast_le.mpr Rat.toRat_toDyadic_le
  have hu := cast_lt_toReal_toDyadic_add x prec
  dsimp only [rat]
  split_ifs with h
  · exact ⟨_, _, rfl, hu, by linarith⟩
  · refine ⟨_, _, rfl, hu, ?_⟩
    rw [Dyadic.toReal_add, Dyadic.toReal_step_nat, add_sub_cancel_right]
    exact hl.lt_of_ne fun h' ↦ h (Rat.cast_injective h')

theorem rat_isOptimalUpTo (x : ℚ) (prec : ℕ) :
    ((rat x prec).map Dyadic.toReal).IsOptimalUpTo {(x : ℝ)} (2 ^ prec)⁻¹ := by
  obtain ⟨l, u, h, hl, hu⟩ := exists_rat_eq_Icc x prec
  rw [h]
  exact Interval.isOptimalUpTo_map_Icc _ ⟨x, rfl, hl.le⟩ ⟨x, rfl, hu.le⟩

/-- The endpoints of `ratBall c r d prec` are finite and less than `2 ^ (-prec)` away from those
of the ball. -/
theorem exists_ratBall_eq_Icc (c r : ℤ) (d prec : ℕ) :
    ∃ l u : Dyadic, ratBall c r d prec = Interval.Icc l u ∧
      ((c : ℝ) - r) / d < l.toReal + (2 ^ prec : ℝ)⁻¹ ∧
      u.toReal - (2 ^ prec : ℝ)⁻¹ < ((c : ℝ) + r) / d := by
  obtain ⟨l, _, h₁, hl, -⟩ := exists_rat_eq_Icc (mkRat (c - r) d) prec
  obtain ⟨_, u, h₂, -, hu⟩ := exists_rat_eq_Icc (mkRat (c + r) d) prec
  refine ⟨l, u, by rw [ratBall, h₁, h₂]; rfl, ?_, ?_⟩
  · simpa [Rat.mkRat_eq_div] using hl
  · simpa [Rat.mkRat_eq_div] using hu

/-- Every point of `ratBall c r d prec` is within the diameter of the ball plus one rounding step
of any point of the ball. -/
theorem abs_sub_lt_of_mem_ratBall {y : ℝ} {c r : ℤ} {d : ℕ} (hy : |y - c / d| ≤ r / d)
    {prec : ℕ} {t : ℝ} (ht : t ∈ ratBall c r d prec) :
    |t - y| < 2 * (r / d) + (2 ^ prec : ℝ)⁻¹ := by
  obtain ⟨l, u, h, h₁, h₂⟩ := exists_ratBall_eq_Icc c r d prec
  rw [h] at ht
  obtain ⟨h₃, h₄⟩ := (mem_mk_coe t l u).mp ht
  rw [sub_div] at h₁
  rw [add_div] at h₂
  obtain ⟨hy₁, hy₂⟩ := abs_sub_le_iff.mp hy
  rw [abs_sub_lt_iff]
  constructor <;> linarith

theorem scientific_isOptimalUpTo (m : ℕ) (s : Bool) (e prec : ℕ) :
    ((scientific m s e prec).map Dyadic.toReal).IsOptimalUpTo
      {(OfScientific.ofScientific m s e : ℝ)} (2 ^ prec)⁻¹ := by
  cases s
  · have h : (OfScientific.ofScientific m false e : ℝ) = (m * (10 : Dyadic) ^ e).toReal := by
      simp [NNRatCast.ofScientific_eq_ite]
    rw [h]
    exact Interval.isOptimalUpTo_map_Icc _ ⟨_, rfl, le_add_of_nonneg_right (by positivity)⟩
      ⟨_, rfl, sub_le_self _ (by positivity)⟩
  · have hd : 0 < 10 ^ e := Nat.pow_pos (by decide)
    have h : (OfScientific.ofScientific m true e : ℝ) = (mkRat m (10 ^ e) : ℚ) := by
      simp [NNRatCast.ofScientific_eq_ite, Rat.cast_mkRat_of_ne_zero]
    rw [h, scientific, ite_eq_left rfl, natDiv_eq_rat m prec hd]
    exact_mod_cast rat_isOptimalUpTo (mkRat m (10 ^ e)) prec

end Inclusion.IntervalDyadicReal
