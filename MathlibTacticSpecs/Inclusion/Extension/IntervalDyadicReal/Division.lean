import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Basic

/-!
# The quotient of dyadic intervals is optimal up to its precision
-/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal
open Filter
open scoped Topology

/-! ### Rounded quotients -/

theorem div_lt_fdiv_add (a b : Dyadic) (prec : ℕ) :
    a.toReal / b.toReal < (Dyadic.fdiv a b prec).toReal + (2 ^ prec : ℝ)⁻¹ := by
  cases b with
  | zero => simp [Dyadic.fdiv, Dyadic.divAtPrec, Dyadic.toReal]
  | ofOdd n k hn =>
    simpa [Dyadic.fdiv, Dyadic.divAtPrec, Dyadic.toReal] using
      cast_lt_toReal_toDyadic_add (a.toRat / (Dyadic.ofOdd n k hn).toRat) prec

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
    ((⟨divBound false a b prec, divBound true a' b' prec⟩ : Interval Dyadic).map
      Dyadic.toReal).IsOptimalUpTo s (2 ^ prec)⁻¹ where
  lb c hc := by
    rcases a with _ | a
    · exact not_bddBelow_iff.mp (hbot rfl) c
    rcases b with _ | b
    · have hc : Dyadic.toReal 0 < c - _ := WithBot.coe_lt_coe.mp hc
      rw [Dyadic.toReal_zero] at hc
      obtain ⟨y, hy, hys⟩ := mem_closure_iff.mp (hzero (.inl rfl)) (Set.Iio c) isOpen_Iio
        (hc.trans_le (sub_le_self c (by positivity)))
      exact ⟨y, hys, hy⟩
    · have hc : (Dyadic.fdiv a b prec).toReal < c - _ := WithBot.coe_lt_coe.mp hc
      exact ⟨_, hlb a b rfl rfl, by linarith [div_lt_fdiv_add a b prec]⟩
  ub c hc := by
    rcases a' with _ | a
    · exact not_bddAbove_iff.mp (htop rfl) c
    rcases b' with _ | b
    · have hc : c + _ < Dyadic.toReal 0 := WithTop.coe_lt_coe.mp hc
      rw [Dyadic.toReal_zero] at hc
      obtain ⟨y, hy, hys⟩ := mem_closure_iff.mp (hzero (.inr rfl)) (Set.Ioi c) isOpen_Ioi
        ((le_add_of_nonneg_right (by positivity)).trans_lt hc)
      exact ⟨y, hys, hy⟩
    · have hc : c + _ < (Dyadic.cdiv a b prec).toReal := WithTop.coe_lt_coe.mp hc
      exact ⟨_, hub a b rfl rfl, by linarith [cdiv_sub_lt_div a b prec]⟩

/-! ### Points of an interval near its infinite endpoints and near zero -/

section Points

variable {I : Interval Dyadic} {x : ℝ}

-- The local `grind` rules of Mathlib's `Division.lean`.
attribute [local grind unfold] WithBot.some WithTop.some
attribute [local grind norm ←] WithBot.coe_zero WithTop.coe_zero
  WithBot.none_eq_bot WithTop.none_eq_top
attribute [local grind =] WithBot.coe_le_iff WithTop.le_coe_iff
  WithBot.lt_iff_exists WithTop.lt_iff_exists

theorem pos_of_mem (hx : x ∈ I) (h : 0 < I.lb) : 0 < x := by
  grind [Dyadic.toReal_zero]

theorem neg_of_mem (hx : x ∈ I) (h : I.ub < 0) : x < 0 := by
  grind [Dyadic.toReal_zero]

theorem exists_pos_mem (hx : x ∈ I) (h : 0 < I.ub) : ∃ y : ℝ, y ∈ I ∧ 0 < y := by
  rcases lt_or_ge 0 x with h0 | h0
  · exact ⟨x, hx, h0⟩
  obtain ⟨lb, ub⟩ := I
  cases ub with
  | top => exact ⟨1, ⟨hx.1.trans (WithBot.coe_le_coe.mpr (by linarith)), le_top⟩, one_pos⟩
  | coe u =>
    refine ⟨u.toReal, toReal_ub_mem hx rfl, ?_⟩
    rw [← Dyadic.toReal_zero]
    exact Dyadic.toReal_lt_toReal.mpr (WithTop.coe_lt_coe.mp h)

theorem exists_neg_mem (hx : x ∈ I) (h : I.lb < 0) : ∃ y : ℝ, y ∈ I ∧ y < 0 := by
  rcases lt_or_ge x 0 with h0 | h0
  · exact ⟨x, hx, h0⟩
  obtain ⟨lb, ub⟩ := I
  cases lb with
  | bot => exact ⟨-1, ⟨bot_le, (WithTop.coe_le_coe.mpr (by linarith)).trans hx.2⟩, neg_one_lt_zero⟩
  | coe l =>
    refine ⟨l.toReal, toReal_lb_mem hx rfl, ?_⟩
    rw [← Dyadic.toReal_zero]
    exact Dyadic.toReal_lt_toReal.mpr (WithBot.coe_lt_coe.mp h)

theorem lb_neg_or_ub_pos (hx : x ∈ I) (h : ¬(I.lb = 0 ∧ I.ub = 0)) : I.lb < 0 ∨ 0 < I.ub := by
  by_contra! hc
  obtain ⟨l, hl, hl0⟩ := WithBot.coe_le_iff.mp hc.1
  obtain ⟨u, hu, hu0⟩ := WithTop.le_coe_iff.mp hc.2
  have hlu : l ≤ u := by grind
  grind

theorem zero_mem (hl : I.lb ≤ 0) (hu : 0 ≤ I.ub) : (0 : ℝ) ∈ I := by
  rw [← Dyadic.toReal_zero]
  exact ⟨Dyadic.toRealOrderEmbedding.withBotMap.monotone hl,
    Dyadic.toRealOrderEmbedding.withTopMap.monotone hu⟩

theorem eventually_mem_atTop (hx : x ∈ I) (h : I.ub = ⊤) : ∀ᶠ t : ℝ in atTop, t ∈ I :=
  (eventually_ge_atTop x).mono fun t ht ↦
    ⟨hx.1.trans (WithBot.coe_le_coe.mpr ht), by simp [Interval.map, h]⟩

theorem eventually_mem_atBot (hx : x ∈ I) (h : I.lb = ⊥) : ∀ᶠ t : ℝ in atBot, t ∈ I :=
  (eventually_le_atBot x).mono fun t ht ↦
    ⟨by simp [Interval.map, h], (WithTop.coe_le_coe.mpr ht).trans hx.2⟩

theorem eventually_mem_nhdsGT_zero (hx : x ∈ I) (hl : I.lb ≤ 0) (hu : 0 < I.ub) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ I := by
  obtain ⟨y, hy, hy0⟩ := exists_pos_mem hx hu
  filter_upwards [Ioo_mem_nhdsGT hy0] with t ht
  exact ⟨(zero_mem hl hu.le).1.trans (WithBot.coe_le_coe.mpr ht.1.le),
    (WithTop.coe_le_coe.mpr ht.2.le).trans hy.2⟩

theorem eventually_mem_nhdsLT_zero (hx : x ∈ I) (hl : I.lb < 0) (hu : 0 ≤ I.ub) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ I := by
  obtain ⟨y, hy, hy0⟩ := exists_neg_mem hx hl
  filter_upwards [Ioo_mem_nhdsLT hy0] with t ht
  exact ⟨hy.1.trans (WithBot.coe_le_coe.mpr ht.1.le),
    (WithTop.coe_le_coe.mpr ht.2.le).trans (zero_mem hl.le hu).2⟩

end Points

/-! ### Unbounded sets of quotients -/

section Unbounded

variable {f : ℝ → ℝ} {l : Filter ℝ} [l.NeBot] {r : ℝ} {s : Set ℝ}

theorem not_bdd_of_tendsto_atTop (hf : Tendsto f l atTop) (h : ∀ᶠ t in l, r * f t ∈ s) :
    (0 < r → ¬BddAbove s) ∧ (r < 0 → ¬BddBelow s) := by
  refine ⟨fun hr ↦ not_bddAbove_iff.mpr fun c ↦ ?_, fun hr ↦ not_bddBelow_iff.mpr fun c ↦ ?_⟩
  · obtain ⟨t, ht, hts⟩ := (((hf.const_mul_atTop hr).eventually_gt_atTop c).and h).exists
    exact ⟨_, hts, ht⟩
  · obtain ⟨t, ht, hts⟩ := (((hf.const_mul_atTop_of_neg hr).eventually_lt_atBot c).and h).exists
    exact ⟨_, hts, ht⟩

theorem not_bdd_of_tendsto_atBot (hf : Tendsto f l atBot) (h : ∀ᶠ t in l, r * f t ∈ s) :
    (0 < r → ¬BddBelow s) ∧ (r < 0 → ¬BddAbove s) := by
  have := not_bdd_of_tendsto_atTop (r := -r) (s := s) (tendsto_neg_atBot_atTop.comp hf)
    (by simpa using h)
  simpa [and_comm] using this

end Unbounded

/-! ### `div` and `inv` -/

section Div

variable {I J : Interval Dyadic} {x₀ y₀ : ℝ} {s : Set ℝ}

section

attribute [local grind unfold] WithBot.some WithTop.some
attribute [local grind norm ←] WithBot.none_eq_bot WithTop.none_eq_top

/-- The quotients by an interval that excludes `0`. -/
theorem isOptimalUpTo_div_of_lb_pos_or_ub_neg (hx₀ : x₀ ∈ I) (hy₀ : y₀ ∈ J)
    (hs : ∀ x y : ℝ, x ∈ I → y ∈ J → x / y ∈ s) (hJ : 0 < J.lb ∨ J.ub < 0) (prec : ℕ) :
    ((div I J prec).map Dyadic.toReal).IsOptimalUpTo s (2 ^ prec)⁻¹ := by
  -- An infinite endpoint of `I` makes `s` unbounded.
  have hIt (h : I.ub = ⊤) := not_bdd_of_tendsto_atTop (r := y₀⁻¹) (s := s) tendsto_id
    ((eventually_mem_atTop hx₀ h).mono fun x hx ↦ div_eq_inv_mul x y₀ ▸ hs x y₀ hx hy₀)
  have hIb (h : I.lb = ⊥) := not_bdd_of_tendsto_atBot (r := y₀⁻¹) (s := s) tendsto_id
    ((eventually_mem_atBot hx₀ h).mono fun x hx ↦ div_eq_inv_mul x y₀ ▸ hs x y₀ hx hy₀)
  have hy₀_pos (h : 0 < J.lb) : 0 < y₀⁻¹ := inv_pos.mpr (pos_of_mem hy₀ h)
  have hy₀_neg (h : J.ub < 0) : y₀⁻¹ < 0 := inv_lt_zero.mpr (neg_of_mem hy₀ h)
  -- An infinite endpoint of `J` makes `0` a limit of `s`.
  have hJ0 : J.lb = ⊥ ∨ J.ub = ⊤ → 0 ∈ closure s := by
    rintro (h | h)
    · exact mem_closure_of_tendsto (tendsto_id.const_div_atBot x₀)
        ((eventually_mem_atBot hy₀ h).mono fun y hy ↦ hs x₀ y hx₀ hy)
    · exact mem_closure_of_tendsto (tendsto_id.const_div_atTop x₀)
        ((eventually_mem_atTop hy₀ h).mono fun y hy ↦ hs x₀ y hx₀ hy)
  unfold div
  split_ifs
  iterate 6
    · refine isOptimalUpTo_divBound ?_ ?_ ?_ ?_ ?_ <;> grind [toReal_lb_mem, toReal_ub_mem]
  all_goals tauto

end

/-- An enclosure with endpoints `0`, `-∞` or `∞`. -/
theorem isOptimalUpTo_of_zero_mem {E : Interval Dyadic} {ε : ℝ} (hε : 0 ≤ ε) (h0 : 0 ∈ s)
    (hl : E.lb = 0 ∨ E.lb = ⊥ ∧ ¬BddBelow s) (hu : E.ub = 0 ∨ E.ub = ⊤ ∧ ¬BddAbove s) :
    (E.map Dyadic.toReal).IsOptimalUpTo s ε where
  lb c hc := by
    rcases hl with h | ⟨-, h⟩
    · rw [Interval.map, h] at hc
      have hc : Dyadic.toReal 0 < c - ε := WithBot.coe_lt_coe.mp hc
      exact ⟨0, h0, by linarith [Dyadic.toReal_zero]⟩
    · exact not_bddBelow_iff.mp h c
  ub c hc := by
    rcases hu with h | ⟨-, h⟩
    · rw [Interval.map, h] at hc
      have hc : c + ε < Dyadic.toReal 0 := WithTop.coe_lt_coe.mp hc
      exact ⟨0, h0, by linarith [Dyadic.toReal_zero]⟩
    · exact not_bddAbove_iff.mp h c

/-- The quotients by an interval that contains `0`. -/
theorem isOptimalUpTo_div_of_lb_nonpos_of_ub_nonneg (hx₀ : x₀ ∈ I) (hy₀ : y₀ ∈ J)
    (hs : ∀ x y : ℝ, x ∈ I → y ∈ J → x / y ∈ s) (hl : J.lb ≤ 0) (hu : 0 ≤ J.ub) (prec : ℕ) :
    ((div I J prec).map Dyadic.toReal).IsOptimalUpTo s (2 ^ prec)⁻¹ := by
  have h0 : 0 ∈ s := by simpa using hs x₀ 0 hx₀ (zero_mem hl hu)
  -- Small denominators of either sign make `s` unbounded.
  have hJp (h : 0 < J.ub) (x : ℝ) (hx : x ∈ I) :=
    not_bdd_of_tendsto_atTop (r := x) (s := s) tendsto_inv_nhdsGT_zero
      ((eventually_mem_nhdsGT_zero hy₀ hl h).mono fun y hy ↦ div_eq_mul_inv x y ▸ hs x y hx hy)
  have hJn (h : J.lb < 0) (x : ℝ) (hx : x ∈ I) :=
    not_bdd_of_tendsto_atBot (r := x) (s := s) tendsto_inv_nhdsLT_zero
      ((eventually_mem_nhdsLT_zero hy₀ h hu).mono fun y hy ↦ div_eq_mul_inv x y ▸ hs x y hx hy)
  have hI := lb_neg_or_ub_pos hx₀
  have hIp := exists_pos_mem hx₀
  have hIn := exists_neg_mem hx₀
  unfold div
  split_ifs
  iterate 6 exact absurd ‹_› (by order)
  · exact isOptimalUpTo_of_zero_mem (by positivity) h0 (.inl rfl) (.inl rfl)
  all_goals
    refine isOptimalUpTo_of_zero_mem (by positivity) h0 ?_ ?_ <;>
      grind +splitImp [Interval.Ici, Interval.Iic, Interval.univ]

/-- `div` is optimal up to `2 ^ (-prec)` on all nonempty intervals. -/
theorem div_isOptimalUpToPrec₂ : IsOptimalUpToPrec₂ div (· / ·) := by
  rintro I J prec ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ -
  have hs (x y : ℝ) (hx : x ∈ I) (hy : y ∈ J) :
      x / y ∈ Set.image2 (· / ·) (ToSet.toSet I) (ToSet.toSet J) := Set.mem_image2_of_mem hx hy
  by_cases hJ : 0 < J.lb ∨ J.ub < 0
  · exact isOptimalUpTo_div_of_lb_pos_or_ub_neg hx₀ hy₀ hs hJ prec
  · rw [not_or, not_lt, not_lt] at hJ
    exact isOptimalUpTo_div_of_lb_nonpos_of_ub_nonneg hx₀ hy₀ hs hJ.1 hJ.2 prec

/-- `inv` is optimal up to `2 ^ (-prec)` on every nonempty interval. -/
theorem inv_isOptimalUpToPrec : IsOptimalUpToPrec inv (·⁻¹) := by
  intro I prec hI _
  have h := div_isOptimalUpToPrec₂ (.singleton 1) I prec (by simp [toSet_singleton]) hI
    (Set.subset_univ _)
  simpa [inv, toSet_singleton] using h

end Div

end Inclusion.IntervalDyadicReal
