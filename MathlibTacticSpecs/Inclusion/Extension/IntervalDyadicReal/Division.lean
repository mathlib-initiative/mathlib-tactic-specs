import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
import MathlibTacticSpecs.Inclusion.Extension.Interval.Basic
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Basic

/-!
# The quotient of dyadic intervals is optimal up to its precision
-/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal
open Filter

/-! ### Rounded quotients -/

theorem div_lt_fdiv_add (a b : Dyadic) (prec : ℕ) :
    a.toReal / b.toReal < (Dyadic.fdiv a b prec).toReal + (2 ^ prec : ℝ)⁻¹ := by
  have := cast_lt_toReal_toDyadic_add (a.toRat / b.toRat) prec
  cases b <;> simp_all [Dyadic.fdiv, Dyadic.divAtPrec, Dyadic.toReal]

theorem cdiv_sub_lt_div (a b : Dyadic) (prec : ℕ) :
    (Dyadic.cdiv a b prec).toReal - (2 ^ prec : ℝ)⁻¹ < a.toReal / b.toReal := by
  have := div_lt_fdiv_add (-a) b prec
  rw [Dyadic.toReal_neg, neg_div] at this
  rw [Dyadic.cdiv, Dyadic.toReal_neg]
  linarith

/-- The bounds of `divBound` are optimal for `s` when the finite quotients belong to `s`, and the
limits that replace the other quotients are limits of `s`. -/
theorem isOptimalUpTo_divBound {a b a' b' : Option Dyadic} {prec : ℕ} {s : Set ℝ}
    (hlb : ∀ x y, a = some x → b = some y → x.toReal / y.toReal ∈ s)
    (hub : ∀ x y, a' = some x → b' = some y → x.toReal / y.toReal ∈ s)
    (hbot : a = none → ¬BddBelow s) (htop : a' = none → ¬BddAbove s)
    (hzero : b = none ∨ b' = none → 0 ∈ closure s) :
    ((Interval.Icc (divBound false a b prec) (divBound true a' b' prec)).map
      Dyadic.toReal).IsOptimalUpTo s (2 ^ prec)⁻¹ := by
  refine Interval.isOptimalUpTo_map _ ?_ ?_
  · rcases a with _ | a
    · exact .inl ⟨rfl, hbot rfl⟩
    rcases b with _ | b
    · exact .inr ⟨0, rfl, 0, hzero (.inl rfl), by simp⟩
    · exact .inr ⟨_, rfl, _, subset_closure (hlb a b rfl rfl), (div_lt_fdiv_add a b prec).le⟩
  · rcases a' with _ | a
    · exact .inl ⟨rfl, htop rfl⟩
    rcases b' with _ | b
    · exact .inr ⟨0, rfl, 0, hzero (.inr rfl), by simp⟩
    · exact .inr ⟨_, rfl, _, subset_closure (hub a b rfl rfl), (cdiv_sub_lt_div a b prec).le⟩

-- Some of the local `grind` rules of Mathlib's `Division.lean`.
attribute [local grind unfold] WithBot.some WithTop.some
attribute [local grind norm ←] WithBot.coe_zero WithTop.coe_zero
  WithBot.none_eq_bot WithTop.none_eq_top
attribute [local grind =] WithBot.lt_iff_exists WithTop.lt_iff_exists

/-! ### Points of an interval -/

section Points

variable {I : Interval Dyadic} {x : ℝ}

theorem zero_mem_iff : (0 : ℝ) ∈ I ↔ I.lb ≤ 0 ∧ 0 ≤ I.ub := by
  rw [← Dyadic.toReal_zero]
  exact and_congr (Dyadic.toRealOrderEmbedding.withBotMap.le_iff_le (b := 0))
    (Dyadic.toRealOrderEmbedding.withTopMap.le_iff_le (a := 0))

theorem exists_pos_mem (hx : x ∈ I) (h : 0 < I.ub) : ∃ y : ℝ, y ∈ I ∧ 0 < y := by
  refine Interval.exists_lt_of_lt_ub (E := I.map Dyadic.toReal) hx ?_
  rw [← Dyadic.toReal_zero]
  exact Dyadic.toRealOrderEmbedding.strictMono.withTop_map h

theorem exists_neg_mem (hx : x ∈ I) (h : I.lb < 0) : ∃ y : ℝ, y ∈ I ∧ y < 0 := by
  refine Interval.exists_lt_of_lb_lt (E := I.map Dyadic.toReal) hx ?_
  rw [← Dyadic.toReal_zero]
  exact Dyadic.toRealOrderEmbedding.strictMono.withBot_map h

theorem convex_toSet (I : Interval Dyadic) : Convex ℝ (ToSet.toSet I : Set ℝ) :=
  Set.OrdConnected.convex ⟨fun _ ha _ hb _ ht ↦ Interval.mem_Icc_of_le ha ht.1 ht.2 hb⟩

end Points

/-! ### `div` and `inv` -/

section Div

variable {I J : Interval Dyadic} {x₀ y₀ : ℝ} {s : Set ℝ}

/-- A set that contains all large multiples of `q` is unbounded on the side of `q`. -/
theorem not_bdd_of_eventually_mul_mem {q : ℝ} (h : ∀ᶠ r in atTop, r * q ∈ s) :
    (0 < q → ¬BddAbove s) ∧ (q < 0 → ¬BddBelow s) := by
  refine ⟨fun hq ↦ not_bddAbove_iff.mpr fun c ↦ ?_, fun hq ↦ not_bddBelow_iff.mpr fun c ↦ ?_⟩
  · obtain ⟨r, hr, hrs⟩ := (((tendsto_id.atTop_mul_const hq).eventually_gt_atTop c).and h).exists
    exact ⟨_, hrs, hr⟩
  · obtain ⟨r, hr, hrs⟩ :=
      (((tendsto_id.atTop_mul_const_of_neg hq).eventually_lt_atBot c).and h).exists
    exact ⟨_, hrs, hr⟩

/-- The quotients by an interval that excludes `0`. -/
theorem isOptimalUpTo_div_of_zero_notMem (hx₀ : x₀ ∈ I) (hy₀ : y₀ ∈ J) (hJ : (0 : ℝ) ∉ J)
    (hs : ∀ x y : ℝ, x ∈ I → y ∈ J → x / y ∈ s) (prec : ℕ) :
    ((div I J prec).map Dyadic.toReal).IsOptimalUpTo s (2 ^ prec)⁻¹ := by
  -- An infinite endpoint of `I` makes `s` unbounded.
  have hIt (h : I.ub = ⊤) : (0 < y₀ → ¬BddAbove s) ∧ (y₀ < 0 → ¬BddBelow s) := by
    simpa using not_bdd_of_eventually_mul_mem (q := y₀⁻¹) (s := s)
      ((eventually_mem_atTop hx₀ h).mono fun x hx ↦ hs x y₀ hx hy₀)
  have hIb (h : I.lb = ⊥) : (y₀ < 0 → ¬BddAbove s) ∧ (0 < y₀ → ¬BddBelow s) := by
    simpa using not_bdd_of_eventually_mul_mem (q := -y₀⁻¹) (s := s)
      ((tendsto_neg_atTop_atBot.eventually (eventually_mem_atBot hx₀ h)).mono fun x hx ↦ by
        simpa [div_eq_mul_inv] using hs (-x) y₀ hx hy₀)
  -- An infinite endpoint of `J` makes `0` a limit of `s`.
  have hJ0 : J.lb = ⊥ ∨ J.ub = ⊤ → 0 ∈ closure s := by
    rintro (h | h)
    · exact mem_closure_of_tendsto (tendsto_id.const_div_atBot x₀)
        ((eventually_mem_atBot hy₀ h).mono fun y hy ↦ hs x₀ y hx₀ hy)
    · exact mem_closure_of_tendsto (tendsto_id.const_div_atTop x₀)
        ((eventually_mem_atTop hy₀ h).mono fun y hy ↦ hs x₀ y hx₀ hy)
  rw [zero_mem_iff, not_and_or, not_le, not_le] at hJ
  unfold div
  split_ifs
  iterate 6
    · refine isOptimalUpTo_divBound ?_ ?_ ?_ ?_ ?_ <;>
        grind [toReal_lb_mem, toReal_ub_mem, Dyadic.toReal_zero]
  all_goals tauto

/-- An enclosure with endpoints `0`, `-∞` or `∞`. -/
theorem isOptimalUpTo_of_zero_mem {E : Interval Dyadic} {ε : ℝ} (hε : 0 ≤ ε) (h0 : 0 ∈ s)
    (hl : E.lb = 0 ∨ E.lb = ⊥ ∧ ¬BddBelow s) (hu : E.ub = 0 ∨ E.ub = ⊤ ∧ ¬BddAbove s) :
    (E.map Dyadic.toReal).IsOptimalUpTo s ε :=
  Interval.isOptimalUpTo_map _ (hl.symm.imp_right (⟨0, ·, 0, subset_closure h0, by simpa⟩))
    (hu.symm.imp_right (⟨0, ·, 0, subset_closure h0, by simpa⟩))

/-- The quotients by an interval that contains `0`. -/
theorem isOptimalUpTo_div_of_zero_mem (hx₀ : x₀ ∈ I) (hJ : (0 : ℝ) ∈ J)
    (hs : ∀ x y : ℝ, x ∈ I → y ∈ J → x / y ∈ s) (prec : ℕ) :
    ((div I J prec).map Dyadic.toReal).IsOptimalUpTo s (2 ^ prec)⁻¹ := by
  have h0 : 0 ∈ s := by simpa using hs x₀ 0 hx₀ hJ
  -- `J` contains `y / r` for `r ≥ 1`, so a nonzero quotient `x / y` makes `s` unbounded.
  have hq (x y : ℝ) (hx : x ∈ I) (hy : y ∈ J) :
      (0 < x / y → ¬BddAbove s) ∧ (x / y < 0 → ¬BddBelow s) := by
    refine not_bdd_of_eventually_mul_mem ((eventually_ge_atTop 1).mono fun r hr ↦ ?_)
    have hyr : r⁻¹ * y ∈ J := (convex_toSet J).smul_mem_of_zero_mem hJ hy
      ⟨by positivity, inv_le_one_of_one_le₀ hr⟩
    convert hs x _ hx hyr using 1
    field
  have hI (h : ¬(I.lb = 0 ∧ I.ub = 0)) : I.lb < 0 ∨ 0 < I.ub := by
    grind [zero_mem_iff, Dyadic.toReal_zero]
  have hIp := exists_pos_mem hx₀
  have hIn := exists_neg_mem hx₀
  have hJp := exists_pos_mem hJ
  have hJn := exists_neg_mem hJ
  obtain ⟨hl, hu⟩ := zero_mem_iff.mp hJ
  rw [div, ite_eq_right hl.not_gt, ite_eq_right hu.not_gt]
  split_ifs
  all_goals
    refine isOptimalUpTo_of_zero_mem (by positivity) h0 ?_ ?_ <;>
      grind +splitImp [Interval.singleton, Interval.Ici, Interval.Iic, Interval.univ,
        div_pos_iff, div_neg_iff]

/-- `div` is optimal up to `2 ^ (-prec)` on all nonempty intervals. -/
theorem div_isOptimalUpToPrec₂ : IsOptimalUpToPrec₂ div (· / ·) := by
  rintro I J prec ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ -
  have hs (x y : ℝ) (hx : x ∈ I) (hy : y ∈ J) :
      x / y ∈ Set.image2 (· / ·) (ToSet.toSet I) (ToSet.toSet J) := Set.mem_image2_of_mem hx hy
  by_cases hJ : (0 : ℝ) ∈ J
  · exact isOptimalUpTo_div_of_zero_mem hx₀ hJ hs prec
  · exact isOptimalUpTo_div_of_zero_notMem hx₀ hy₀ hJ hs prec

/-- `inv` is optimal up to `2 ^ (-prec)` on every nonempty interval. -/
theorem inv_isOptimalUpToPrec : IsOptimalUpToPrec inv (·⁻¹) := by
  intro I prec hI _
  simpa [inv] using div_isOptimalUpToPrec₂ (.singleton 1) I prec (by simp) hI (by simp)

end Div

end Inclusion.IntervalDyadicReal
