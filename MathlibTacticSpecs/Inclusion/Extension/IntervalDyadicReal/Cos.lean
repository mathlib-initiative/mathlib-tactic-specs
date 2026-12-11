import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Cos
import MathlibTacticSpecs.Inclusion.Extension.Interval.Basic
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Rational

/-!
# The cosine of a dyadic interval is optimal up to its precision
-/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal
open scoped Nat

/-! ### `cosDoubling` -/

theorem two_mul_sub_one_eq (J : Interval Dyadic) :
    ((Interval.singleton 2).mul J).sub (Interval.singleton 1) = J.map (fun t ↦ 2 * t - 1) := by
  rw [singleton_mul_eq_map (by decide)]
  rcases J with ⟨_ | l, _ | u⟩ <;> rfl

theorem add_one_div_two_mem {J : Interval Dyadic} {z : ℝ}
    (hz : z ∈ ((Interval.singleton 2).mul J).sub (Interval.singleton 1)) : (z + 1) / 2 ∈ J := by
  rw [two_mul_sub_one_eq, mem_iff_mem_map, Interval.map_map, Interval.mem_map_iff] at hz
  simp only [Function.comp_apply, Dyadic.toReal_sub, Dyadic.toReal_mul, Dyadic.toReal_ofNat,
    Dyadic.toReal_one] at hz
  grind

/-- Every point of one doubling step of `E` is less than `2 ^ (-p)` away from `2 * t ^ 2 - 1` for a
point `t` of `E`. -/
theorem exists_abs_sub_lt_of_mem_doubling {E : Interval Dyadic} {w : ℝ} (hw : w ∈ E) {p : ℕ}
    {z : ℝ}
    (hz : z ∈ roundOut (((Interval.singleton 2).mul (E.pow 2)).sub (Interval.singleton 1)) p) :
    ∃ t : ℝ, t ∈ E ∧ |z - (2 * t ^ 2 - 1)| < (2 ^ p : ℝ)⁻¹ := by
  have hw' : 2 * w ^ 2 - 1 ∈ ((Interval.singleton 2).mul (E.pow 2)).sub (Interval.singleton 1) :=
    sub_mem (mul_mem (ofNat_mem 2) (pow_mem 2 hw)) (ofNat_mem 1)
  obtain ⟨z', hz', hzz'⟩ := exists_abs_sub_lt_of_mem_roundOut hw' hz
  obtain ⟨t, ht, htz⟩ := exists_pow_eq_of_mem_pow hw (add_one_div_two_mem hz')
  refine ⟨t, ht, ?_⟩
  rw [htz]
  convert hzz' using 2
  ring

/-- The map `t ↦ 2 * t ^ 2 - 1` near a point `c` with `|c| ≤ 1`. -/
theorem abs_two_mul_sq_sub_le {t c δ : ℝ} (hc : |c| ≤ 1) (ht : |t - c| ≤ δ) :
    |(2 * t ^ 2 - 1) - (2 * c ^ 2 - 1)| ≤ 4 * δ + 2 * δ ^ 2 := by
  have h : (2 * t ^ 2 - 1) - (2 * c ^ 2 - 1) = 2 * (t - c) * ((t - c) + 2 * c) := by ring
  have h2 : |(t - c) + 2 * c| ≤ δ + 2 :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_two]; linarith)
  rw [h, abs_mul, abs_mul, abs_two]
  nlinarith [abs_nonneg (t - c), mul_le_mul ht h2 (abs_nonneg _) ((abs_nonneg _).trans ht)]

/-- `cosDoubling` in point form: if every point of `E` is close to `cos (θ / 2 ^ k)` for some
`θ ∈ s`, then every point of `cosDoubling k E p` is close to `cos θ` for some `θ ∈ s`. An error
`δ` is tracked as `δ + 2 ^ (-p) / 3 ≤ 4 * a + 8 * a ^ 2`, where each doubling multiplies `a` by
`4`. -/
theorem cosDoubling_tight {s : Set ℝ} {p : ℕ} (k : ℕ) {E : Interval Dyadic} {a : ℝ}
    (ha0 : 0 ≤ a) (hka : 4 ^ k * a ≤ 1 / 8) {w : ℝ} (hw : w ∈ E)
    (hE : ∀ t : ℝ, t ∈ E →
      ∃ θ ∈ s, |t - Real.cos (θ / 2 ^ k)| + (2 ^ p : ℝ)⁻¹ / 3 ≤ 4 * a + 8 * a ^ 2)
    {t : ℝ} (ht : t ∈ cosDoubling k E p) :
    ∃ θ ∈ s, |t - Real.cos θ| + (2 ^ p : ℝ)⁻¹ / 3 ≤ 4 * (4 ^ k * a) + 8 * (4 ^ k * a) ^ 2 := by
  induction k generalizing E a w with
  | zero => simpa using hE t (by simpa [cosDoubling] using ht)
  | succ k ih =>
    have h4 : (4 : ℝ) ^ (k + 1) * a = 4 ^ k * (4 * a) := by ring
    rw [cosDoubling] at ht
    rw [h4] at hka ⊢
    refine ih (by positivity) hka
      (roundOut_mem (sub_mem (mul_mem (ofNat_mem 2) (pow_mem 2 hw)) (ofNat_mem 1)) p)
      (fun z hz ↦ ?_) ht
    -- One step is `δ ↦ 4 * δ + 2 * δ ^ 2 + 2 ^ (-p)`, where `δ ≤ 5 * a` and `a ≤ 1 / 32`.
    obtain ⟨t', ht', hzt'⟩ := exists_abs_sub_lt_of_mem_doubling hw hz
    obtain ⟨θ, hθ, hδ⟩ := hE t' ht'
    have h1 := abs_two_mul_sq_sub_le (Real.abs_cos_le_one (θ / 2 ^ (k + 1))) (le_refl |t' - _|)
    have h2 := abs_sub_le z (2 * t' ^ 2 - 1) (2 * Real.cos (θ / 2 ^ (k + 1)) ^ 2 - 1)
    have hδ0 := abs_nonneg (t' - Real.cos (θ / 2 ^ (k + 1)))
    have hδ5 : |t' - Real.cos (θ / 2 ^ (k + 1))| ≤ 5 * a := by
      have hu : (0 : ℝ) < (2 ^ p : ℝ)⁻¹ := by positivity
      have ha : a ≤ 1 / 32 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 4 ^ k)) ha0]
      nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha)]
    have hdouble : Real.cos (θ / 2 ^ k) = 2 * Real.cos (θ / 2 ^ (k + 1)) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]
      congr
      ring
    refine ⟨θ, hθ, ?_⟩
    rw [hdouble]
    nlinarith [pow_le_pow_left₀ hδ0 hδ5 2, sq_nonneg a]

/-- `cosDoubling` at the working precision `prec + 2 * k + 8` of `cos`: an error of three working
steps before the doublings is at most `2 ^ (-prec - 1)` after them. -/
theorem cosDoubling_tight_of_working_prec {s : Set ℝ} {k prec : ℕ} {E : Interval Dyadic} {w : ℝ}
    (hw : w ∈ E)
    (hE : ∀ z : ℝ, z ∈ E →
      ∃ θ ∈ s, |z - Real.cos (θ / 2 ^ k)| ≤ 3 * (2 ^ (prec + 2 * k + 8) : ℝ)⁻¹)
    {t : ℝ} (ht : t ∈ cosDoubling k E (prec + 2 * k + 8)) :
    ∃ θ ∈ s, |t - Real.cos θ| ≤ (2 ^ (prec + 1) : ℝ)⁻¹ := by
  have hA : (4 : ℝ) ^ k * (2 ^ (prec + 2 * k + 8) : ℝ)⁻¹ = (2 ^ prec : ℝ)⁻¹ / 256 := by
    rw [pow_add, pow_add, pow_mul]
    norm_num
    field
  have he : (0 : ℝ) < (2 ^ prec : ℝ)⁻¹ := by positivity
  have he1 : (2 ^ prec : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hu : (0 : ℝ) < (2 ^ (prec + 2 * k + 8) : ℝ)⁻¹ := by positivity
  obtain ⟨θ, hθs, hθ⟩ := cosDoubling_tight k hu.le (by rw [hA]; linarith) hw (fun z hz ↦ by
    obtain ⟨θ, hθs, hθ⟩ := hE z hz
    exact ⟨θ, hθs, by nlinarith [sq_nonneg ((2 ^ (prec + 2 * k + 8) : ℝ)⁻¹)]⟩) ht
  rw [hA] at hθ
  rw [pow_succ, mul_inv]
  exact ⟨θ, hθs, by nlinarith [mul_le_mul_of_nonneg_left he1 he.le]⟩

/-! ### `cosTaylor` -/

/-- The remainder bound behind the number of terms that `cos` sums. -/
theorem pow_div_factorial_le {y : ℝ} {m n p : ℕ} (hy : |y| ≤ (2 ^ m : ℝ)⁻¹)
    (hp : p ≤ (2 * m + 1) * n) : |y| ^ (2 * n) / (2 * n)! ≤ (2 ^ p : ℝ)⁻¹ := by
  calc |y| ^ (2 * n) / (2 * n)!
    _ ≤ ((2 ^ m : ℝ)⁻¹) ^ (2 * n) / 2 ^ n := by
      have h₂ : (2 : ℝ) ^ n ≤ (2 * n)! := by
        exact_mod_cast (Nat.le_mul_of_pos_right _ n.factorial_pos).trans
          n.two_pow_mul_factorial_le_factorial_two_mul
      gcongr
    _ = (2 ^ ((2 * m + 1) * n) : ℝ)⁻¹ := by
      rw [inv_pow, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
      congr 2
      ring
    _ ≤ (2 ^ p : ℝ)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hp)

/-- At an argument `y` with `|y| ≤ 2 ^ (-m)` and with enough terms, every point of the Taylor
enclosure is within three steps of `cos y`. -/
theorem abs_sub_cos_lt_of_mem_cosTaylor {y : Dyadic} {m n p : ℕ} (hy : |y.toReal| ≤ (2 ^ m : ℝ)⁻¹)
    (hp : p ≤ (2 * m + 1) * n) {z : ℝ} (hz : z ∈ cosTaylor y n p) :
    |z - Real.cos y.toReal| < 3 * (2 ^ p : ℝ)⁻¹ := by
  obtain ⟨hterm, hsum⟩ := hypergeomPartialSum_spec (Int.castRingHom ℝ) (fun _ ↦ -y.toRat.num ^ 2)
    (fun j ↦ y.toRat.den ^ 2 * ((2 * j + 1) * (2 * j + 2))) (fun j ↦ by positivity) 0
    (fun m ↦ (-1) ^ m * y.toReal ^ (2 * m) / (2 * m)!) (fun j ↦ by
      push_cast [Dyadic.toReal, Rat.cast_def, eq_intCast, mul_add_one, Nat.factorial_succ, pow_add]
      field) n
  refine (abs_sub_lt_of_mem_ratBall ?_ hz).trans_le ?_
  · convert Real.abs_cos_sub_sum_range_le
      (hy.trans (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))) n using 1
    · simp [← hsum]
    · simpa [abs_div] using congrArg abs hterm
  · convert (by linarith [pow_div_factorial_le hy hp] :
      2 * (|y.toReal| ^ (2 * n) / (2 * n)!) + (2 ^ p : ℝ)⁻¹ ≤ 3 * (2 ^ p : ℝ)⁻¹) using 3
    simpa [abs_div] using congrArg abs hterm

/-! ### `cos` -/

/-- Halving `b` a further `m` times beyond its size brings it below `2 ^ (-m)`. -/
theorem toReal_div_two_pow_clog_le (b : Dyadic) (m : ℕ) :
    b.toReal / 2 ^ (Nat.clog 2 ⌈b.toRat⌉₊ + m) ≤ (2 ^ m : ℝ)⁻¹ := by
  have hb : b.toReal ≤ 2 ^ Nat.clog 2 ⌈b.toRat⌉₊ := by
    rw [Dyadic.toReal]
    exact_mod_cast Nat.ceil_le.mp (Nat.le_pow_clog one_lt_two _)
  rw [div_le_iff₀ (by positivity), pow_add]
  exact hb.trans_eq (by field)

/-- The hull of the Taylor enclosures at two points `0 ≤ a ≤ b ≤ 2 ^ (-m)`: it contains `cos b`,
and each of its points is within three steps of a value of `cos` on `[a, b]`. -/
theorem cosTaylor_Icc_tight {a b : Dyadic} {m n p : ℕ} (ha : 0 ≤ a.toReal)
    (hab : a.toReal ≤ b.toReal) (hbm : b.toReal ≤ (2 ^ m : ℝ)⁻¹) (hp : p ≤ (2 * m + 1) * n) :
    Real.cos b.toReal ∈ Interval.Icc (cosTaylor b n p).lb (cosTaylor a n p).ub ∧
      ∀ z : ℝ, z ∈ Interval.Icc (cosTaylor b n p).lb (cosTaylor a n p).ub →
        ∃ θ ∈ Set.Icc a.toReal b.toReal, |z - Real.cos θ| ≤ 3 * (2 ^ p : ℝ)⁻¹ := by
  have hm1 : (2 ^ m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have ha' : |a.toReal| ≤ (2 ^ m : ℝ)⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb' : |b.toReal| ≤ (2 ^ m : ℝ)⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
  -- The two cosines lie in their Taylor enclosures, and `cos` is antitone between them.
  have hcb : Real.cos b.toReal ∈ cosTaylor b n p := cosTaylor_mem (hb'.trans hm1) n p
  have hca : Real.cos a.toReal ∈ cosTaylor a n p := cosTaylor_mem (ha'.trans hm1) n p
  have hmono : Real.cos b.toReal ≤ Real.cos a.toReal :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.two_le_pi]) hab
  refine ⟨Interval.mem_Icc_of_le hcb le_rfl hmono hca, fun z hz ↦ ?_⟩
  rcases lt_or_ge z (Real.cos b.toReal) with h | h
  · -- Below `cos b`, `z` is a point of the Taylor enclosure at `b`.
    have hzb : z ∈ cosTaylor b n p := ⟨hz.1, (WithTop.coe_le_coe.mpr h.le).trans hcb.2⟩
    exact ⟨b.toReal, ⟨hab, le_rfl⟩, (abs_sub_cos_lt_of_mem_cosTaylor hb' hp hzb).le⟩
  rcases lt_or_ge (Real.cos a.toReal) z with h' | h'
  · -- Above `cos a`, it is a point of the Taylor enclosure at `a`.
    have hza : z ∈ cosTaylor a n p := ⟨hca.1.trans (WithBot.coe_le_coe.mpr h'.le), hz.2⟩
    exact ⟨a.toReal, ⟨le_rfl, hab⟩, (abs_sub_cos_lt_of_mem_cosTaylor ha' hp hza).le⟩
  -- In between, `z` is a value of `cos`.
  obtain ⟨θ, hθ, rfl⟩ := intermediate_value_Icc' hab Real.continuous_cos.continuousOn ⟨h, h'⟩
  exact ⟨θ, hθ, by rw [sub_self, abs_zero]; positivity⟩

/-- The enclosure `[-1, 1]` of `cos` is optimal on a set that contains an interval of length
`2 * π`, since `cos` takes every value of `[-1, 1]` there. -/
theorem isOptimalUpTo_Icc_neg_one_one {s : Set ℝ} {a ε : ℝ} (hε : 0 ≤ ε)
    (ha : Set.Icc a (a + 2 * Real.pi) ⊆ s) :
    ((Interval.Icc (-1 : Dyadic) 1 : Interval Dyadic).map Dyadic.toReal).IsOptimalUpTo
      (Real.cos '' s) ε := by
  have h : Set.Icc (-1 : ℝ) 1 ⊆ Real.cos '' s := by
    rw [← Real.range_cos, ← Real.cos_periodic.image_Icc Real.two_pi_pos a]
    exact Set.image_mono ha
  refine Interval.isOptimalUpTo_map_Icc _ ⟨-1, h ⟨le_rfl, by norm_num⟩, ?_⟩
    ⟨1, h ⟨by norm_num, le_rfl⟩, ?_⟩
  · rw [Dyadic.toReal_neg, Dyadic.toReal_one]
    linarith
  · rw [Dyadic.toReal_one]
    linarith

/-- `cos` is optimal up to `2 ^ (-prec)` on every nonempty interval. -/
theorem cos_isOptimalUpToPrec : IsOptimalUpToPrec cos Real.cos := by
  rintro I prec ⟨x₀, hx₀⟩ -
  have hε : (0 : ℝ) < (2 ^ prec)⁻¹ := by positivity
  rw [image_eq_image_abs Real.cos_abs]
  unfold cos
  split
  next a b hJ =>
    rw [hJ]
    split
    next h7 =>
      have := Dyadic.toReal_lt_toReal.mpr h7
      rw [Dyadic.toReal_add, Dyadic.toReal_ofNat] at this
      exact isOptimalUpTo_Icc_neg_one_one hε.le
        fun θ hθ ↦ (mem_mk_coe θ a b).mpr ⟨hθ.1, by linarith [hθ.2, Real.pi_lt_d2]⟩
    next h7 =>
      extract_lets k p taylor
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      have hak : (a >>> k).toReal = a.toReal / 2 ^ k := Dyadic.toReal_shiftRight_nat _ _
      have hbk : (b >>> k).toReal = b.toReal / 2 ^ k := Dyadic.toReal_shiftRight_nat _ _
      obtain ⟨h0a, hab, hbm⟩ : 0 ≤ (a >>> k).toReal ∧ (a >>> k).toReal ≤ (b >>> k).toReal ∧
          (b >>> k).toReal ≤ (2 ^ Nat.sqrt prec : ℝ)⁻¹ := by
        obtain ⟨hax, hxb⟩ := (mem_mk_coe |x₀| a b).mp (hJ ▸ abs_mem hx₀)
        have ha0 : 0 ≤ a.toReal := by
          simpa [WithBot.optionSome_eq_some, ← Dyadic.toReal_le_toReal] using
            (Interval.abs_lb_nonneg I).trans_eq (congrArg Interval.lb hJ)
        rw [hak, hbk]
        exact ⟨by positivity, by gcongr; exact hax.trans hxb, toReal_div_two_pow_clog_le b _⟩
      obtain ⟨hmem, hE⟩ := cosTaylor_Icc_tight h0a hab hbm (Nat.lt_mul_div_succ p (by lia)).le
      rw [hak, hbk] at hE
      rw [hbk] at hmem
      -- In terms of the angles of `[a, b]`.
      replace hE (z : ℝ) (hz : z ∈ Interval.Icc (taylor b).lb (taylor a).ub) :
          ∃ θ ∈ Set.Icc a.toReal b.toReal,
            |z - Real.cos (θ / 2 ^ k)| ≤ 3 * (2 ^ p : ℝ)⁻¹ := by
        obtain ⟨θ', hθ', h⟩ := hE z hz
        exact ⟨θ' * 2 ^ k, ⟨(div_le_iff₀ h2k).mp hθ'.1, (le_div_iff₀ h2k).mp hθ'.2⟩,
          by rwa [mul_div_cancel_right₀ _ h2k.ne']⟩
      have hw := cosDoubling_mem hmem p
      -- Every point of the result is within `2 ^ (-prec)` of a value of `cos` on `I.abs = [a, b]`:
      -- half from the doublings and half from the last rounding.
      refine Interval.isOptimalUpTo_of_forall_exists_abs_sub_le (roundOut_mem hw (prec + 1))
        fun z hz ↦ ?_
      obtain ⟨t, ht, hzt⟩ := exists_abs_sub_lt_of_mem_roundOut hw hz
      obtain ⟨θ, hθ, htθ⟩ := cosDoubling_tight_of_working_prec hmem hE ht
      refine ⟨_, ⟨θ, (mem_mk_coe θ a b).mpr hθ, rfl⟩, ?_⟩
      rw [pow_succ, mul_inv] at hzt htθ
      linarith [abs_sub_le z t (Real.cos θ)]
  next hne =>
    -- `I.abs` has a finite lower endpoint and no finite upper endpoint.
    have h0 := Interval.abs_lb_nonneg I
    rcases hJ : I.abs with ⟨_ | a, _ | b⟩
    · rw [hJ] at h0
      exact absurd h0 (not_le.mpr (WithBot.bot_lt_coe 0))
    · rw [hJ] at h0
      exact absurd h0 (not_le.mpr (WithBot.bot_lt_coe 0))
    · exact isOptimalUpTo_Icc_neg_one_one hε.le fun θ hθ ↦ (mem_Ici_coe θ a).mpr hθ.1
    · exact (hne a b hJ).elim

end Inclusion.IntervalDyadicReal
