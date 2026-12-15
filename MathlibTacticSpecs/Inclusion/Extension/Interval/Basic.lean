import MathlibTacticSpecs.Inclusion.Spec

/-! # Lemmas on `Interval.IsOptimalUpTo` -/

namespace Inclusion.Interval

variable {α : Type*} {s : Set ℝ} {ε : ℝ}

/-- A nonempty interval whose lower endpoint is below `c` has a point below `c`. -/
theorem exists_lt_of_lb_lt {E : Interval ℝ} {w c : ℝ} (hw : w ∈ E) (hc : E.lb < c) :
    ∃ t ∈ E, t < c := by
  obtain ⟨x, hx, hxc⟩ := WithBot.lt_iff_exists_coe_btwn.mp hc
  exact ⟨min w x, ⟨le_min hw.1 hx.le, (WithTop.coe_le_coe.mpr (min_le_left w x)).trans hw.2⟩,
    (min_le_right w x).trans_lt (WithBot.coe_lt_coe.mp hxc)⟩

/-- A nonempty interval whose upper endpoint is above `c` has a point above `c`. -/
theorem exists_lt_of_lt_ub {E : Interval ℝ} {w c : ℝ} (hw : w ∈ E) (hc : c < E.ub) :
    ∃ t ∈ E, c < t := by
  obtain ⟨x, hcx, hx⟩ := WithTop.lt_iff_exists_coe_btwn.mp hc
  exact ⟨max w x, ⟨hw.1.trans (WithBot.coe_le_coe.mpr (le_max_left w x)), max_le hw.2 hx.le⟩,
    (WithTop.coe_lt_coe.mp hcx).trans_le (le_max_right w x)⟩

/-- An interval is optimal when `s` is unbounded on the side of each infinite endpoint and each
finite endpoint is within `ε` of a limit of `s`. -/
theorem isOptimalUpTo_map (f : α → ℝ) {E : Interval α}
    (hl : E.lb = ⊥ ∧ ¬BddBelow s ∨ ∃ l : α, E.lb = l ∧ ∃ y ∈ closure s, y ≤ f l + ε)
    (hu : E.ub = ⊤ ∧ ¬BddAbove s ∨ ∃ u : α, E.ub = u ∧ ∃ y ∈ closure s, f u - ε ≤ y) :
    (E.map f).IsOptimalUpTo s ε where
  lb c hc := by
    rcases hl with ⟨-, h⟩ | ⟨l, hl, y, hy, hyl⟩
    · exact not_bddBelow_iff.mp h c
    · rw [Interval.map, hl] at hc
      have hyc : y < c := hyl.trans_lt (lt_sub_iff_add_lt.mp (WithBot.coe_lt_coe.mp hc))
      obtain ⟨z, hz, hzs⟩ := mem_closure_iff_nhds.mp hy _ (Iio_mem_nhds hyc)
      exact ⟨z, hzs, hz⟩
  ub c hc := by
    rcases hu with ⟨-, h⟩ | ⟨u, hu, y, hy, hyu⟩
    · exact not_bddAbove_iff.mp h c
    · rw [Interval.map, hu] at hc
      have hcy : c < y := (lt_sub_iff_add_lt.mpr (WithTop.coe_lt_coe.mp hc)).trans_le hyu
      obtain ⟨z, hz, hzs⟩ := mem_closure_iff_nhds.mp hy _ (Ioi_mem_nhds hcy)
      exact ⟨z, hzs, hz⟩

/-- An interval with finite endpoints is optimal when each endpoint is within `ε` of a value of
`s`. -/
theorem isOptimalUpTo_map_Icc (f : α → ℝ) {l u : α} (hl : ∃ y ∈ s, y ≤ f l + ε)
    (hu : ∃ y ∈ s, f u - ε ≤ y) :
    ((Interval.Icc (l : WithBot α) (u : WithTop α)).map f).IsOptimalUpTo s ε :=
  isOptimalUpTo_map f (.inr ⟨l, rfl, hl.imp fun _ h ↦ ⟨subset_closure h.1, h.2⟩⟩)
    (.inr ⟨u, rfl, hu.imp fun _ h ↦ ⟨subset_closure h.1, h.2⟩⟩)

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
    obtain ⟨t, ht, htc⟩ := exists_lt_of_lb_lt hw hc
    obtain ⟨y, hy, hty⟩ := h t ht
    exact ⟨y, hy, by linarith [(abs_le.mp hty).1]⟩
  ub c hc := by
    obtain ⟨t, ht, htc⟩ := exists_lt_of_lt_ub hw hc
    obtain ⟨y, hy, hty⟩ := h t ht
    exact ⟨y, hy, by linarith [(abs_le.mp hty).2]⟩

/-- An interval that is optimal for `s` up to `ε` is optimal up to `ε + δ` for a set `t` that has a
value within `δ` of each value of `s`. -/
theorem IsOptimalUpTo.congr_of_forall_exists_abs_sub_le {E : Interval ℝ} {t : Set ℝ} {δ : ℝ}
    (hE : E.IsOptimalUpTo s ε) (h : ∀ y ∈ s, ∃ z ∈ t, |y - z| ≤ δ) :
    E.IsOptimalUpTo t (ε + δ) where
  lb c hc := by
    obtain ⟨y, hy, hyc⟩ := hE.lb (c := c - δ) (by convert hc using 2; ring)
    obtain ⟨z, hz, hyz⟩ := h y hy
    exact ⟨z, hz, by linarith [(abs_le.mp hyz).1]⟩
  ub c hc := by
    obtain ⟨y, hy, hcy⟩ := hE.ub (c := c + δ) (by convert hc using 2; ring)
    obtain ⟨z, hz, hyz⟩ := h y hy
    exact ⟨z, hz, by linarith [(abs_le.mp hyz).2]⟩

end Inclusion.Interval
