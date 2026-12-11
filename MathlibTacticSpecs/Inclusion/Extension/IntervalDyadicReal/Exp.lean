import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Rational

/-!
# The exponential of a dyadic interval is optimal up to its precision

The error of an enclosure is tracked on the logarithms of its points, where taking a power
multiplies it by the exponent.
-/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal
open scoped Nat

/-! ### Errors on logarithms -/

/-- A point within `u` of `exp y` has a logarithm within `4 * u` of `y`, when `|y| + 4 * u ≤ 1`. -/
theorem exists_exp_eq_of_abs_sub_exp_le {t y u : ℝ} (hyu : |y| + 4 * u ≤ 1)
    (ht : |t - Real.exp y| ≤ u) : ∃ s : ℝ, Real.exp s = t ∧ |s - y| ≤ 4 * u := by
  have hu : 0 ≤ u := (abs_nonneg _).trans ht
  have key (b : ℝ) (hb : -1 ≤ b) : Real.exp b + u ≤ Real.exp (b + 4 * u) := by
    have h : 1 / 4 ≤ Real.exp b := by linarith [Real.exp_neg_one_gt_d9, Real.exp_le_exp.mpr hb]
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp (4 * u)]
  have hl : Real.exp (y - 4 * u) ≤ t := by
    have := key (y - 4 * u) (by linarith [neg_abs_le y])
    rw [sub_add_cancel] at this
    linarith [abs_le.mp ht]
  have hr : t ≤ Real.exp (y + 4 * u) := by
    linarith [key y (by linarith [neg_abs_le y]), abs_le.mp ht]
  have ht0 : 0 < t := (Real.exp_pos _).trans_le hl
  exact ⟨Real.log t, Real.exp_log ht0, abs_sub_le_iff.mpr
    ⟨by linarith [(Real.log_le_iff_le_exp ht0).mpr hr],
      by linarith [(Real.le_log_iff_exp_le ht0).mpr hl]⟩⟩

/-- An error on the logarithm, as an error on the value. -/
theorem abs_exp_sub_exp_le {x y : ℝ} (h : |x - y| ≤ 1) :
    |Real.exp x - Real.exp y| ≤ Real.exp y * (2 * |x - y|) := by
  have : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
    rw [Real.exp_sub]
    field
  rw [this, abs_mul, Real.abs_exp]
  gcongr
  exact Real.abs_exp_sub_one_le h

/-! ### The Taylor enclosure -/

/-- The remainder bound behind the number of terms that `expPoint` sums. -/
theorem pow_mul_succ_div_factorial_le {y : ℝ} {m n p : ℕ} (hy : |y| ≤ (2 ^ m : ℝ)⁻¹)
    (hp : p + 2 ≤ (m + 1) * n) : |y| ^ n * (n.succ / (n ! * n)) ≤ (2 ^ p : ℝ)⁻¹ := by
  have hn : 0 < n := Nat.pos_of_lt_mul_left hp
  have h : (n.succ / (n ! * n) : ℝ) ≤ 4 / 2 ^ n := by
    have h₁ : 2 ^ n ≤ 2 * n ! := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
      simpa [pow_succ', add_comm] using Nat.factorial_mul_pow_le_factorial (m := 1) (n := m)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by nlinarith : n.succ * 2 ^ n ≤ 4 * (n ! * n))
  calc |y| ^ n * (n.succ / (n ! * n)) ≤ ((2 ^ m : ℝ)⁻¹) ^ n * (4 / 2 ^ n) := by gcongr
    _ = 4 * (2 ^ ((m + 1) * n) : ℝ)⁻¹ := by
      rw [inv_pow, ← pow_mul, div_eq_mul_inv, mul_left_comm, ← mul_inv, ← pow_add, add_one_mul]
    _ ≤ 4 * (2 ^ (p + 2) : ℝ)⁻¹ := by gcongr; exact one_le_two
    _ = (2 ^ p : ℝ)⁻¹ := by
      rw [pow_add]
      field

/-- Every point of the Taylor enclosure is within two steps of `exp (a / b)`, when
`|a / b| ≤ 2 ^ (-m)` and with enough terms. -/
theorem abs_sub_exp_lt_of_mem_expRatTaylor {a : ℤ} {b m n p : ℕ} (hb : b ≠ 0)
    (hab : |(a : ℝ) / b| ≤ (2 ^ m : ℝ)⁻¹) (hp : p + 3 ≤ (m + 1) * n) {z : ℝ}
    (hz : z ∈ expRatTaylor a b n p) : |z - Real.exp (a / b)| < 2 * (2 ^ p : ℝ)⁻¹ := by
  have hn : 0 < n := Nat.pos_of_lt_mul_left hp
  obtain ⟨hterm, hsum⟩ := hypergeomPartialSum_spec (Int.castRingHom ℝ) (fun _ ↦ a)
    (fun j ↦ b * (j + 1)) (fun j ↦ by positivity) 0 (fun m ↦ ((a : ℝ) / b) ^ m / m !)
    (fun j ↦ by push_cast [eq_intCast, pow_succ, Nat.factorial_succ]; field) n
  rw [expRatTaylor] at hz
  generalize hypergeomPartialSum (R := ℤ) _ _ 0 n = X at hterm hsum hz
  -- The radius of the ball is the remainder bound of `Real.exp_bound`.
  have hr : (((n + 1) * |X.termNum| : ℤ) : ℝ) / (n * X.den : ℕ) =
      |(a : ℝ) / b| ^ n * (n.succ / (n ! * n)) := by
    have hterm' : |(X.termNum : ℝ)| / X.den = |(a : ℝ) / b| ^ n / n ! := by
      simpa [abs_div] using congrArg abs hterm
    push_cast [mul_div_mul_comm, hterm']
    ring
  refine (abs_sub_lt_of_mem_ratBall ?_ hz).trans_le ?_ <;> rw [hr]
  · convert Real.exp_bound (hab.trans (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))) hn using 1
    simp [← hsum, mul_div_mul_left, hn.ne']
  · have := pow_mul_succ_div_factorial_le (p := p + 1) hab hp
    rw [pow_succ, mul_inv] at this
    linarith

/-! ### The powers -/

/-- Each squaring doubles the error `δ` on the logarithms, and the rounding after it adds four
steps. -/
theorem exists_exp_eq_of_mem_squareRoundOut {I : Interval Dyadic} {w θ δ : ℝ} {k p : ℕ}
    (hw : w ∈ I) (hI : ∀ t : ℝ, t ∈ I → ∃ s : ℝ, Real.exp s = t ∧ |s - θ| ≤ δ)
    (hk : 2 ^ k * (|θ| + δ + 4 * (2 ^ p : ℝ)⁻¹) ≤ 1) {t : ℝ} (ht : t ∈ squareRoundOut k I p) :
    ∃ s : ℝ, Real.exp s = t ∧ |s - 2 ^ k * θ| ≤ 2 ^ k * (δ + 4 * (2 ^ p : ℝ)⁻¹) := by
  have hu : (0 : ℝ) < (2 ^ p : ℝ)⁻¹ := by positivity
  induction k generalizing I w θ δ with
  | zero =>
    obtain ⟨s, rfl, hs⟩ := hI t ht
    exact ⟨s, rfl, by simpa using hs.trans (by linarith)⟩
  | succ k ih =>
    rw [squareRoundOut] at ht
    rw [pow_succ, mul_assoc] at hk
    have hstep (t : ℝ) (ht : t ∈ roundOut (I.pow 2) p) :
        ∃ s : ℝ, Real.exp s = t ∧ |s - 2 * θ| ≤ 2 * δ + 4 * (2 ^ p : ℝ)⁻¹ := by
      obtain ⟨_, hv2, htv⟩ := exists_abs_sub_lt_of_mem_roundOut (pow_mem 2 hw) ht
      obtain ⟨_, hv, rfl⟩ := exists_pow_eq_of_mem_pow hw hv2
      obtain ⟨s, rfl, hs⟩ := hI _ hv
      have h2s : |2 * s| + 4 * (2 ^ p : ℝ)⁻¹ ≤ 1 := by
        have hδ : 0 ≤ δ := (abs_nonneg _).trans hs
        have := (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)).trans hk
        rw [abs_mul, abs_two]
        linarith [abs_sub_abs_le_abs_sub s θ]
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat] at htv
      obtain ⟨s', rfl, hs'⟩ := exists_exp_eq_of_abs_sub_exp_le h2s htv.le
      refine ⟨s', rfl, ?_⟩
      rw [abs_le] at hs hs' ⊢
      constructor <;> linarith
    obtain ⟨s, rfl, hs⟩ := ih (roundOut_mem (pow_mem 2 hw) p) hstep
      (by rw [abs_mul, abs_two]; linarith) ht
    exact ⟨s, rfl, by rw [pow_succ, mul_assoc, mul_assoc]; linarith⟩

/-- The powers that undo the argument reduction turn an error of two steps on `exp y` into a
relative error of at most `24 * (m * 2 ^ k)` steps on `exp (m * 2 ^ k * y)`. -/
theorem abs_sub_exp_le_of_mem_pow_squareRoundOut {T : Interval Dyadic} {y : ℝ} {k m p : ℕ}
    (hT : Real.exp y ∈ T)
    (hTy : ∀ t : ℝ, t ∈ T → |t - Real.exp y| ≤ 2 * (2 ^ p : ℝ)⁻¹)
    (hy : |y| ≤ (2 ^ (k + 1) : ℝ)⁻¹) (hp : m * (2 ^ k * (2 ^ p : ℝ)⁻¹) ≤ 1 / 32) {z : ℝ}
    (hz : z ∈ (squareRoundOut k T p).pow m) :
    |z - Real.exp (m * (2 ^ k * y))| ≤
      Real.exp (m * (2 ^ k * y)) * (24 * (m * (2 ^ k * (2 ^ p : ℝ)⁻¹))) := by
  obtain ⟨_, hv, rfl⟩ := exists_pow_eq_of_mem_pow (squareRoundOut_mem hT k p) hz
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  obtain ⟨s, rfl, hs⟩ : ∃ s : ℝ, Real.exp s = _ ∧
      |s - 2 ^ k * y| ≤ 12 * (2 ^ k * (2 ^ p : ℝ)⁻¹) := by
    have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have hku : 2 ^ k * (2 ^ p : ℝ)⁻¹ ≤ 1 / 32 := (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)).trans hp
    have hky : 2 ^ k * |y| ≤ 1 / 2 := by
      calc 2 ^ k * |y| ≤ 2 ^ k * (2 ^ (k + 1) : ℝ)⁻¹ := by gcongr
        _ = 1 / 2 := by
          rw [pow_succ]
          field
    obtain ⟨s, hst, hs⟩ := exists_exp_eq_of_mem_squareRoundOut (θ := y) hT
      (fun t ht ↦ exists_exp_eq_of_abs_sub_exp_le (by nlinarith) (hTy t ht)) (by linarith) hv
    exact ⟨s, hst, by linarith⟩
  have h : |m * s - m * (2 ^ k * y)| ≤ 12 * (m * (2 ^ k * (2 ^ p : ℝ)⁻¹)) := by
    rw [← mul_sub, abs_mul, Nat.abs_cast, mul_left_comm]
    gcongr
  rw [← Real.exp_natCast_mul]
  refine (abs_exp_sub_exp_le (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-! ### `expPoint` and `exp` -/

/-- `exp x` has at most `1.5 * x` bits, since `e < 2 ^ 1.5`. -/
theorem exp_le_two_pow {x : ℝ} {s : ℕ} (h : 3 * x ≤ 2 * s) : Real.exp x ≤ 2 ^ s := by
  rw [← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_natCast_mul, Real.exp_le_exp]
  nlinarith [Real.log_two_gt_d9]

theorem abs_sub_exp_le_of_mem_expPoint {x : Dyadic} {prec k : ℕ} {z : ℝ}
    (hz : z ∈ expPoint x prec k) : |z - Real.exp x.toReal| ≤ (2 ^ prec : ℝ)⁻¹ := by
  unfold expPoint at hz
  extract_lets r m powerBits sizeBits p n T at hz
  have hd : 0 < r.den := r.den_pos
  have hm : 0 < m := Nat.succ_pos _
  -- The reduced argument `y`, with `x = m * 2 ^ k * y` and `|y| ≤ 2 ^ (-k - 1)`.
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = r.num / (r.den * m * 2 ^ k : ℕ) := ⟨_, rfl⟩
  have hxy : x.toReal = m * (2 ^ k * y) := by
    rw [hy, Dyadic.toReal, Rat.cast_def]
    push_cast
    field
  have hnum : 2 * r.num.natAbs < r.den * m := Nat.lt_mul_div_succ _ hd
  have hyk : |y| ≤ (2 ^ (k + 1) : ℝ)⁻¹ := by
    rw [hy, abs_div, Nat.abs_cast, pow_succ, ← Int.cast_abs, ← Int.natCast_natAbs,
      div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast
      (by nlinarith [Nat.two_pow_pos k] : r.num.natAbs * (2 ^ k * 2) ≤ r.den * m * 2 ^ k)
  -- The points of the Taylor enclosure are within two steps of `exp y`.
  have hT : Real.exp y ∈ T := by
    rw [hy]
    exact expRatTaylor_mem r.num (by positivity)
      ((by lia : r.num.natAbs ≤ r.den * m).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)))
      (Nat.succ_pos _) p
  have hTy (t : ℝ) (ht : t ∈ T) : |t - Real.exp y| ≤ 2 * (2 ^ p : ℝ)⁻¹ := by
    rw [hy] at hyk ⊢
    exact (abs_sub_exp_lt_of_mem_expRatTaylor (by positivity) hyk
      (Nat.lt_mul_div_succ (p + 2) (by lia)) ht).le
  -- The guard bits of `p` absorb the powers and the size of `exp x`.
  have hexp : Real.exp x.toReal ≤ 2 ^ sizeBits := by
    apply exp_le_two_pow
    have h : 3 * r.num.toNat < 2 * r.den * sizeBits := Nat.lt_mul_div_succ _ (by positivity)
    rw [Dyadic.toReal, Rat.cast_def, mul_div_assoc', div_le_iff₀ (by positivity)]
    exact_mod_cast (by lia : 3 * r.num ≤ 2 * sizeBits * r.den)
  have hp : 2 ^ sizeBits * (m * (2 ^ k * (2 ^ p : ℝ)⁻¹)) ≤ (2 ^ prec : ℝ)⁻¹ / 256 := by
    have hm' : (m : ℝ) ≤ 2 ^ (m.log2 + 1) := by exact_mod_cast Nat.lt_log2_self.le
    calc _ ≤ 2 ^ sizeBits * (2 ^ (m.log2 + 1) * (2 ^ k * (2 ^ p : ℝ)⁻¹)) := by gcongr
      _ = _ := by
        simp only [p, powerBits, pow_add]
        field
  obtain ⟨z', hz', hzz'⟩ := exists_abs_sub_lt_of_mem_roundOut
    (pow_mem m (squareRoundOut_mem hT k p)) hz
  have hz'x : |z' - Real.exp x.toReal| ≤ 24 * ((2 ^ prec : ℝ)⁻¹ / 256) := by
    have hN : m * (2 ^ k * (2 ^ p : ℝ)⁻¹) ≤ (2 ^ prec : ℝ)⁻¹ / 256 :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)).trans hp
    have hε : (2 ^ prec : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have := abs_sub_exp_le_of_mem_pow_squareRoundOut hT hTy hyk (by linarith) hz'
    rw [← hxy] at this
    calc _ ≤ _ := this
      _ ≤ 2 ^ sizeBits * (24 * (m * (2 ^ k * (2 ^ p : ℝ)⁻¹))) := by gcongr
      _ ≤ _ := by linarith
  -- Half of `2 ^ (-prec)` goes to the last rounding.
  rw [pow_succ, mul_inv] at hzz'
  linarith [abs_sub_le z z' (Real.exp x.toReal), abs_nonneg (z - z')]

/-- `exp` is optimal up to `2 ^ (-prec)` on every nonempty interval. -/
theorem exp_isOptimalUpToPrec : IsOptimalUpToPrec exp Real.exp := by
  rintro ⟨lb, ub⟩ prec ⟨x₀, hx₀⟩ -
  have hpoint (x : Dyadic) : ((expPoint x prec).map Dyadic.toReal).IsOptimalUpTo
      {Real.exp x.toReal} (2 ^ prec)⁻¹ :=
    Interval.isOptimalUpTo_of_forall_exists_abs_sub_le (expPoint_mem x prec)
      fun z hz ↦ ⟨_, rfl, abs_sub_exp_le_of_mem_expPoint hz⟩
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · cases lb with
    | bot =>
      -- The result's lower endpoint is `0`, the limit of `exp` at `-∞`.
      have hc : (0 : Dyadic).toReal < c - (2 ^ prec)⁻¹ := WithBot.coe_lt_coe.mp hc
      rw [Dyadic.toReal_zero] at hc
      have hc0 : 0 < c := hc.trans_le (sub_le_self c (by positivity))
      obtain ⟨x, hxc, hx⟩ := ((Real.tendsto_exp_atBot.eventually_lt_const hc0).and
        (Filter.eventually_le_atBot x₀)).exists
      exact ⟨_, ⟨x, ⟨bot_le, (WithTop.coe_le_coe.mpr hx).trans hx₀.2⟩, rfl⟩, hxc⟩
    | coe l =>
      obtain ⟨_, rfl, hlc⟩ := (hpoint l).lb hc
      exact ⟨_, ⟨l.toReal, toReal_lb_mem hx₀ rfl, rfl⟩, hlc⟩
  · cases ub with
    | top =>
      -- The interval is unbounded above, and so is `exp` on it.
      obtain ⟨x, hcx, hx⟩ := ((Real.tendsto_exp_atTop.eventually_gt_atTop c).and
        (Filter.eventually_ge_atTop x₀)).exists
      exact ⟨_, ⟨x, ⟨hx₀.1.trans (WithBot.coe_le_coe.mpr hx), le_top⟩, rfl⟩, hcx⟩
    | coe u =>
      obtain ⟨_, rfl, hcu⟩ := (hpoint u).ub hc
      exact ⟨_, ⟨u.toReal, toReal_ub_mem hx₀ rfl, rfl⟩, hcu⟩

end Inclusion.IntervalDyadicReal
