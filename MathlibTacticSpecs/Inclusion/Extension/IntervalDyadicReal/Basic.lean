import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Basic
import Mathlib.Tactic.Linarith
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Dyadic
import MathlibTacticSpecs.Inclusion.Spec

/-! # Lemmas on dyadic intervals used by the specifications -/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal
open Filter

theorem cast_lt_toReal_toDyadic_add (x : ℚ) (prec : ℕ) :
    (x : ℝ) < (x.toDyadic prec).toReal + (2 ^ prec : ℝ)⁻¹ := by
  rw [← Dyadic.toReal_step_nat, ← Dyadic.toReal_add, ← Dyadic.ofIntWithPrec_one]
  exact Rat.cast_lt.mpr Rat.lt_toRat_toDyadic_add

theorem lt_toReal_roundDown_add (x : Dyadic) (prec : ℕ) :
    x.toReal < (x.roundDown prec).toReal + (2 ^ prec : ℝ)⁻¹ := by
  rw [← Dyadic.toDyadic_toRat]
  exact cast_lt_toReal_toDyadic_add x.toRat prec

theorem toReal_roundUp_lt_add (x : Dyadic) (prec : ℕ) :
    (x.roundUp prec).toReal < x.toReal + (2 ^ prec : ℝ)⁻¹ := by
  have := lt_toReal_roundDown_add (-x) prec
  rw [Dyadic.roundUp_eq_neg_roundDown_neg]
  simp only [Dyadic.toReal_neg] at this ⊢
  linarith

/-- A finite lower endpoint of a nonempty interval is a point of it. -/
theorem toReal_lb_mem {I : Interval Dyadic} {x : ℝ} (hx : x ∈ I) {l : Dyadic} (hl : I.lb = l) :
    l.toReal ∈ I := by
  grind [WithBot.coe_inj]

/-- A finite upper endpoint of a nonempty interval is a point of it. -/
theorem toReal_ub_mem {I : Interval Dyadic} {x : ℝ} (hx : x ∈ I) {u : Dyadic} (hu : I.ub = u) :
    u.toReal ∈ I := by
  grind [WithTop.coe_inj]

theorem eventually_mem_atTop {I : Interval Dyadic} {x : ℝ} (hx : x ∈ I) (h : I.ub = ⊤) :
    ∀ᶠ t : ℝ in atTop, t ∈ I :=
  (eventually_ge_atTop x).mono fun t ht ↦
    ⟨hx.1.trans (WithBot.coe_le_coe.mpr ht), by simp [Interval.map, h]⟩

theorem eventually_mem_atBot {I : Interval Dyadic} {x : ℝ} (hx : x ∈ I) (h : I.lb = ⊥) :
    ∀ᶠ t : ℝ in atBot, t ∈ I :=
  (eventually_le_atBot x).mono fun t ht ↦
    ⟨by simp [Interval.map, h], (WithTop.coe_le_coe.mpr ht).trans hx.2⟩

/-- Every point of `roundOut J prec` is less than `2 ^ (-prec)` away from a point of `J`. -/
theorem exists_abs_sub_lt_of_mem_roundOut {J : Interval Dyadic} {w z : ℝ} (hw : w ∈ J) {prec : ℕ}
    (hz : z ∈ roundOut J prec) : ∃ z' : ℝ, z' ∈ J ∧ |z - z'| < (2 ^ prec : ℝ)⁻¹ := by
  obtain ⟨hzl, hzu⟩ := mem_roundOut_iff.mp hz
  by_cases hl : ∃ l : Dyadic, J.lb = l ∧ z < l.toReal
  · obtain ⟨l, hlJ, hzl'⟩ := hl
    exact ⟨l.toReal, toReal_lb_mem hw hlJ, by grind [lt_toReal_roundDown_add l prec]⟩
  by_cases hu : ∃ u : Dyadic, J.ub = u ∧ u.toReal < z
  · obtain ⟨u, huJ, hzu'⟩ := hu
    exact ⟨u.toReal, toReal_ub_mem hw huJ, by grind [toReal_roundUp_lt_add u prec]⟩
  exact ⟨z, by grind, by simp⟩

section Converse

-- The local `grind` rules of Mathlib's `Interval/Basic.lean`.
attribute [local grind unfold] WithBot.some WithTop.some
attribute [local grind norm ←] WithBot.coe_zero WithTop.coe_zero
  WithBot.none_eq_bot WithTop.none_eq_top

/-- The converse of `abs_mem`: every point of `I.abs` is the absolute value of a point of `I`. -/
theorem exists_abs_eq_of_mem_abs {I : Interval Dyadic} {y : ℝ} (hy : y ∈ I.abs) :
    ∃ x : ℝ, x ∈ I ∧ |x| = y := by
  suffices 0 ≤ y ∧ (y ∈ I ∨ -y ∈ I) by grind
  revert hy
  fun_cases Interval.abs with grind [Interval.Ici, Dyadic.toReal_neg, Dyadic.toReal_zero]

/-- The converse of `sub_mem`: every point of `I.sub J` is the difference of a point of `I` and a
point of `J`, when both are nonempty. -/
theorem exists_sub_eq_of_mem_sub {I J : Interval Dyadic} {x₀ y₀ z : ℝ} (hx₀ : x₀ ∈ I)
    (hy₀ : y₀ ∈ J) (hz : z ∈ I.sub J) : ∃ x ∈ I, ∃ y ∈ J, x - y = z := by
  by_cases hl : ∃ a : Dyadic, I.lb = a ∧ z + y₀ < a.toReal
  · obtain ⟨a, ha, h⟩ := hl
    exact ⟨a.toReal, toReal_lb_mem hx₀ ha, a.toReal - z,
      by grind [Interval.sub, Dyadic.toReal_sub], by ring⟩
  by_cases hu : ∃ b : Dyadic, I.ub = b ∧ b.toReal < z + y₀
  · obtain ⟨b, hb, h⟩ := hu
    exact ⟨b.toReal, toReal_ub_mem hx₀ hb, b.toReal - z,
      by grind [Interval.sub, Dyadic.toReal_sub], by ring⟩
  exact ⟨z + y₀, by grind, y₀, hy₀, by ring⟩

end Converse

theorem exists_abs_Icc_eq_Icc (l u : Dyadic) :
    ∃ a b : Dyadic, (Interval.Icc (l : WithBot Dyadic) (u : WithTop Dyadic)).abs =
      Interval.Icc a b := by
  dsimp only [Interval.abs, Interval.Icc]
  split_ifs <;> exact ⟨_, _, rfl⟩

/-- A nonzero even power of `I` raises the endpoints of `I.abs` to that power. -/
theorem pow_eq_abs_map (I : Interval Dyadic) {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    I.pow n = I.abs.map (· ^ n) := by
  have hb (a : Dyadic) : WithBot.map (· ^ n) (some (-a)) = some (a ^ n) :=
    congrArg some (he.neg_pow a)
  have ht (a : Dyadic) : WithTop.map (· ^ n) (some (-a)) = some (a ^ n) :=
    congrArg some (he.neg_pow a)
  obtain ⟨lb, ub⟩ := I
  cases lb <;> cases ub <;>
    simp [Interval.pow, hn, Nat.even_iff.mp he, Interval.abs, Interval.Ici, Interval.map] <;>
    split_ifs <;> simp [*]
  rfl

/-- The converse of `pow_mem`: every point of `I.pow n` is the `n`-th power of a point of `I`, when
`I` is nonempty. -/
theorem exists_pow_eq_of_mem_pow {I : Interval Dyadic} {n : ℕ} {w z : ℝ} (hw : w ∈ I)
    (hz : z ∈ I.pow n) : ∃ y : ℝ, y ∈ I ∧ y ^ n = z := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨w, hw, by simpa [le_antisymm_iff] using (mem_mk_coe z 1 1).mp hz⟩
  rcases n.even_or_odd with he | ho
  · -- The nonnegative `n`-th root of `z` is a point of `I.abs`.
    rw [pow_eq_abs_map I hn he, mem_iff_mem_map, Interval.map_map, Interval.mem_map_iff] at hz
    simp only [Function.comp_apply, Dyadic.toReal_pow] at hz
    obtain ⟨l, hl, hl0⟩ := WithBot.coe_le_iff.mp (Interval.abs_lb_nonneg I)
    replace hl0 : 0 ≤ l.toReal := by simpa using Dyadic.toReal_le_toReal.mpr hl0
    obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ n = z := by
      have hz0 := (pow_nonneg hl0 n).trans (hz.1 l hl)
      obtain ⟨t, rfl⟩ := IsRealClosed.exists_eq_pow_of_nonneg hz0 hn
      exact ⟨|t|, abs_nonneg t, he.pow_abs t⟩
    have htI : t ∈ I.abs := by grind [pow_le_pow_iff_left₀, abs_mem hw]
    obtain ⟨y, hy, rfl⟩ := exists_abs_eq_of_mem_abs htI
    exact ⟨y, hy, (he.pow_abs y).symm⟩
  · obtain ⟨y, rfl⟩ := IsRealClosed.exists_eq_pow_of_odd z ho
    refine ⟨y, ?_, rfl⟩
    rw [Interval.pow, ite_eq_right hn, ite_eq_left (by simp [Nat.odd_iff.mp ho]), mem_iff_mem_map,
      Interval.map_map] at hz
    grind [Dyadic.toReal_pow, Odd.pow_le_pow]

theorem singleton_mul_eq_map {a : Dyadic} (ha : 0 < a) (J : Interval Dyadic) :
    (Interval.singleton a).mul J = J.map (a * ·) := by
  obtain ⟨_ | l, _ | u⟩ := J <;>
    simp only [Interval.mul, Interval.singleton, WithBot.coe_nonneg, ha.le, ↓reduceIte,
      Interval.mulBound, ha.ne', ite_self, Interval.map] <;>
    rfl

/-- An even function takes the same values on `I` and on `I.abs`. -/
theorem image_eq_image_abs {f : ℝ → ℝ} (hf : ∀ x, f |x| = f x) (I : Interval Dyadic) :
    f '' ToSet.toSet I = f '' ToSet.toSet I.abs := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨|x|, abs_mem hx, hf x⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_abs_eq_of_mem_abs ht
    exact ⟨x, hx, (hf x).symm⟩

/-- An enclosure `c prec` of a constant `y`, read as an operation that ignores its input. -/
theorem isOptimalUpToPrec_const {c : ℕ → Interval Dyadic} {y : ℝ}
    (h : ∀ prec, ((c prec).map Dyadic.toReal).IsOptimalUpTo {y} (2 ^ prec)⁻¹) :
    IsOptimalUpToPrec (fun _ ↦ c) (fun _ ↦ y) := by
  rintro I prec hI -
  rw [hI.image_const]
  exact h prec

@[simp]
theorem toSet_singleton (x : Dyadic) :
    (ToSet.toSet (Interval.singleton x) : Set ℝ) = {x.toReal} :=
  (Set.ext fun t ↦ mem_mk_coe t x x).trans (Set.Icc_self _)

/-- An operation that is optimal on intervals is optimal at a point. -/
theorem IsOptimalUpToPrecOn.isOptimalUpTo_singleton {op : Interval Dyadic → ℕ → Interval Dyadic}
    {f : ℝ → ℝ} {D : Set ℝ} (h : IsOptimalUpToPrecOn op f D) {x : Dyadic} (hx : x.toReal ∈ D)
    (prec : ℕ) :
    ((op (.singleton x) prec).map Dyadic.toReal).IsOptimalUpTo {f x.toReal} (2 ^ prec)⁻¹ := by
  simpa using h (.singleton x) prec (by simp) (by simpa using hx)

end Inclusion.IntervalDyadicReal
