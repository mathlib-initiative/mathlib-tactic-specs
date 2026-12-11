import MathlibTacticSpecs.Inclusion.Spec

/-! # Lemmas on `Interval.IsOptimalUpTo` -/

namespace Inclusion.Interval

variable {α : Type*} {s : Set ℝ} {ε : ℝ}

/-- An interval with finite endpoints is optimal when each endpoint is within `ε` of a value of
`s`. -/
theorem isOptimalUpTo_map_Icc (f : α → ℝ) {l u : α} (hl : ∃ y ∈ s, y ≤ f l + ε)
    (hu : ∃ y ∈ s, f u - ε ≤ y) :
    ((Interval.Icc (l : WithBot α) (u : WithTop α)).map f).IsOptimalUpTo s ε where
  lb c hc := by
    obtain ⟨y, hy, hyl⟩ := hl
    exact ⟨y, hy, hyl.trans_lt (lt_sub_iff_add_lt.mp (WithBot.coe_lt_coe.mp hc))⟩
  ub c hc := by
    obtain ⟨y, hy, hyu⟩ := hu
    exact ⟨y, hy, (lt_sub_iff_add_lt.mpr (WithTop.coe_lt_coe.mp hc)).trans_le hyu⟩

/-- An interval that is optimal for a single point `y` has finite endpoints, within `ε` of `y`. -/
theorem IsOptimalUpTo.exists_eq_Icc {f : α → ℝ} {E : Interval α} {y : ℝ}
    (h : (E.map f).IsOptimalUpTo {y} ε) :
    ∃ l u : α, E = Interval.Icc l u ∧ y ≤ f l + ε ∧ f u - ε ≤ y := by
  have hlb : ↑(y - ε) ≤ (E.map f).lb := not_lt.mp fun hc ↦ by simpa using h.lb hc
  have hub : (E.map f).ub ≤ ↑(y + ε) := not_lt.mp fun hc ↦ by simpa using h.ub hc
  obtain ⟨lb, ub⟩ := E
  cases lb with
  | bot => exact absurd hlb (not_le.mpr (WithBot.bot_lt_coe _))
  | coe l =>
    cases ub with
    | top => exact absurd hub (not_le.mpr (WithTop.coe_lt_top _))
    | coe u =>
      exact ⟨l, u, rfl, sub_le_iff_le_add.mp (WithBot.coe_le_coe.mp hlb),
        sub_le_iff_le_add.mpr (WithTop.coe_le_coe.mp hub)⟩

/-- A nonempty interval each of whose points is within `ε` of a value of `s` is optimal up to
`ε`. An infinite endpoint is covered: it gives points arbitrarily far out, each near a value. -/
theorem isOptimalUpTo_of_forall_exists_abs_sub_le {E : Interval ℝ} {w : ℝ} (hw : w ∈ E)
    (h : ∀ t ∈ E, ∃ y ∈ s, |t - y| ≤ ε) : E.IsOptimalUpTo s ε where
  lb c hc := by
    -- A point `t` of `E` below `c - ε`: the lower endpoint, or any low enough point.
    obtain ⟨t, ht, htc⟩ : ∃ t ∈ E, t < c - ε := by
      cases hl : E.lb with
      | bot =>
        exact ⟨min w (c - ε - 1), ⟨hl ▸ bot_le, (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans
          hw.2⟩, by linarith [min_le_right w (c - ε - 1)]⟩
      | coe l =>
        exact ⟨l, ⟨hl.le, (WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mp (hl ▸ hw.1))).trans
          hw.2⟩, WithBot.coe_lt_coe.mp (hl ▸ hc)⟩
    obtain ⟨y, hy, hty⟩ := h t ht
    exact ⟨y, hy, by linarith [(abs_le.mp hty).1]⟩
  ub c hc := by
    obtain ⟨t, ht, htc⟩ : ∃ t ∈ E, c + ε < t := by
      cases hu : E.ub with
      | top =>
        exact ⟨max w (c + ε + 1), ⟨hw.1.trans (WithBot.coe_le_coe.mpr (le_max_left _ _)),
          hu ▸ le_top⟩, by linarith [le_max_right w (c + ε + 1)]⟩
      | coe u =>
        exact ⟨u, ⟨hw.1.trans (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hu ▸ hw.2))),
          hu.ge⟩, WithTop.coe_lt_coe.mp (hu ▸ hc)⟩
    obtain ⟨y, hy, hty⟩ := h t ht
    exact ⟨y, hy, by linarith [(abs_le.mp hty).2]⟩

end Inclusion.Interval
