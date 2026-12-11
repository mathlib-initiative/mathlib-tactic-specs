import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
import MathlibTacticSpecs.Inclusion.Extension.Interval.Basic
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Basic

/-!
# The logarithm of a dyadic interval is optimal up to its precision
-/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- The endpoints of `logPoint x prec` are finite and within `2 ^ (-prec)` of `log x`. -/
theorem exists_logPoint_eq_Icc (x : Dyadic) (prec : ℕ) :
    ∃ l u : Dyadic, logPoint x prec = Interval.Icc l u ∧
      Real.log x.toReal ≤ l.toReal + (2 ^ prec : ℝ)⁻¹ ∧
      u.toReal - (2 ^ prec : ℝ)⁻¹ ≤ Real.log x.toReal := by
  rw [logPoint]
  split_ifs with hx
  · have hε : (0 : ℝ) ≤ (2 ^ prec)⁻¹ := by positivity
    have h0 : Real.log x.toReal = 0 := by rcases hx with rfl | rfl | rfl <;> simp [Dyadic.toReal]
    refine ⟨0, 0, rfl, ?_, ?_⟩ <;> rw [h0, Dyadic.toReal_zero] <;> linarith
  · obtain ⟨hl, hu⟩ := lowerLog_spec x prec
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [← Dyadic.toReal_step_nat]
      exact hu
    · rw [Dyadic.toReal_add, Dyadic.toReal_step_nat, add_sub_cancel_right]
      exact hl

/-- `log` is optimal up to `2 ^ (-prec)` on every nonempty interval. -/
theorem log_isOptimalUpToPrec : IsOptimalUpToPrec log Real.log := by
  rintro I prec ⟨x₀, hx₀⟩ -
  rw [image_eq_image_abs Real.log_abs]
  -- `log` is unbounded below near `0`.
  have hbot {u : ℝ} (hu : 0 < u) (c : ℝ) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ u ∧ Real.log x < c :=
    ((Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot c).and (Ioo_mem_nhdsGT hu)).exists.imp
      fun x hx ↦ ⟨hx.2.1.le, hx.2.2.le, hx.1⟩
  unfold log
  split
  next l u hJ =>
    rw [hJ]
    have hε : (0 : ℝ) < (2 ^ prec)⁻¹ := by positivity
    obtain ⟨hl₀, hu₀⟩ := (mem_mk_coe |x₀| l u).mp (hJ ▸ abs_mem hx₀)
    -- The values of `Real.log` at the endpoints of `I.abs = [l, u]`.
    have hl : Real.log l.toReal ∈ Real.log '' ToSet.toSet (⟨some l, some u⟩ : Interval Dyadic) :=
      ⟨_, (mem_mk_coe _ l u).mpr ⟨le_rfl, hl₀.trans hu₀⟩, rfl⟩
    have hu : Real.log u.toReal ∈ Real.log '' ToSet.toSet (⟨some l, some u⟩ : Interval Dyadic) :=
      ⟨_, (mem_mk_coe _ l u).mpr ⟨hl₀.trans hu₀, le_rfl⟩, rfl⟩
    obtain ⟨_, u₂, h₂, -, hu₂⟩ := exists_logPoint_eq_Icc u prec
    split_ifs with hl0 hu0
    · -- `I.abs` is the point `0`, and the result is the point `0 = log 0`.
      subst hl0 hu0
      rw [Dyadic.toReal_zero, Real.log_zero] at hl
      exact Interval.isOptimalUpTo_map_Icc _ ⟨_, hl, by rw [Dyadic.toReal_zero]; linarith⟩
        ⟨_, hl, by rw [Dyadic.toReal_zero]; linarith⟩
    · -- `I.abs = [0, u]` with `0 < u`, and the result is `(-∞, max 0 u₂]`.
      subst hl0
      rw [h₂]
      refine ⟨fun c _ ↦ ?_, fun c hc ↦ ?_⟩
      · have hu_pos : 0 < u.toReal := by
          rw [← Dyadic.toReal_zero]
          exact Dyadic.toReal_lt_toReal.mpr
            (lt_of_le_of_ne (Dyadic.toReal_le_toReal.mp (hl₀.trans hu₀)) (Ne.symm hu0))
        obtain ⟨x, hx0, hxu, hxc⟩ := hbot hu_pos c
        exact ⟨_, ⟨x, (mem_mk_coe _ 0 u).mpr ⟨Dyadic.toReal_zero ▸ hx0, hxu⟩, rfl⟩, hxc⟩
      · -- The upper endpoint is that of `log 0 = 0` or that of `log u`.
        have hm := congrArg Interval.ub (Interval.map_hull Dyadic.toRealOrderEmbedding
          (Interval.singleton (0 : Dyadic)) (Interval.Iic (u₂ : WithTop Dyadic)))
        rcases lt_max_iff.mp (hc.trans_eq hm) with h | h
        · have : c + (2 ^ prec)⁻¹ < (0 : Dyadic).toReal := WithTop.coe_lt_coe.mp h
          rw [Dyadic.toReal_zero] at this hl
          exact ⟨_, hl, by rw [Real.log_zero]; linarith⟩
        · have : c + (2 ^ prec)⁻¹ < u₂.toReal := WithTop.coe_lt_coe.mp h
          exact ⟨_, hu, by linarith⟩
    · obtain ⟨l₁, _, h₁, hl₁, -⟩ := exists_logPoint_eq_Icc l prec
      rw [h₁, h₂]
      exact Interval.isOptimalUpTo_map_Icc _ ⟨_, hl, hl₁⟩ ⟨_, hu, hu₂⟩
  next l hJ =>
    rw [hJ]
    -- `log` is unbounded above on `I.abs = [l, ∞)`.
    have hub (c : ℝ) : ∃ y ∈ Real.log '' ToSet.toSet (⟨some l, ⊤⟩ : Interval Dyadic), c < y := by
      obtain ⟨x, hcx, hlx⟩ := ((Real.tendsto_log_atTop.eventually_gt_atTop c).and
        (Filter.eventually_ge_atTop l.toReal)).exists
      exact ⟨_, ⟨x, (mem_Ici_coe _ l).mpr hlx, rfl⟩, hcx⟩
    split_ifs with hl0
    · -- `I.abs = [0, ∞)`, where `log` is also unbounded below.
      subst hl0
      refine ⟨fun c _ ↦ ?_, fun c _ ↦ hub c⟩
      obtain ⟨x, hx0, -, hxc⟩ := hbot one_pos c
      exact ⟨_, ⟨x, (mem_Ici_coe _ 0).mpr (Dyadic.toReal_zero ▸ hx0), rfl⟩, hxc⟩
    · obtain ⟨l₁, _, h₁, hl₁, -⟩ := exists_logPoint_eq_Icc l prec
      rw [h₁]
      refine ⟨fun c hc ↦ ?_, fun c _ ↦ hub c⟩
      have : l₁.toReal < c - (2 ^ prec)⁻¹ := WithBot.coe_lt_coe.mp hc
      exact ⟨_, ⟨_, (mem_Ici_coe _ l).mpr le_rfl, rfl⟩, by linarith⟩
  next hJ =>
    have h0 := Interval.abs_lb_nonneg I
    rw [hJ] at h0
    exact absurd h0 (not_le.mpr (WithBot.bot_lt_coe 0))

end Inclusion.IntervalDyadicReal
