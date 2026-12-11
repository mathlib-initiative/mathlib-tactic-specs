import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Pi
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Cos

/-!
# The enclosures of `π / 2` and `π` are optimal up to their precision
-/

namespace Inclusion.IntervalDyadicReal
open Inclusion.IntervalDyadicReal
open scoped Real

/-- Clamping into `[1, 2]` moves no point away from `π / 2`. -/
theorem abs_pi_div_two_sub_max_min_le (x : Dyadic) :
    |π / 2 - (max 1 (min 2 x)).toReal| ≤ |π / 2 - x.toReal| := by
  rw [Dyadic.toReal_max, Dyadic.toReal_min, Dyadic.toReal_one, Dyadic.toReal_ofNat]
  grind [Real.one_le_pi_div_two, Real.pi_div_two_le_two]

/-- The error of `x + cos x ± b ^ 3` before its last rounding, where `y` is `|cos x|` and `b` is
an upper bound of it with an error of at most `ε`. -/
theorem pow_three_add_pow_three_le {y b ε : ℝ} (hy : 0 ≤ y) (hy4 : y ≤ 1 / 4)
    (hyε : 4 * y ^ 3 ≤ ε) (hε4 : ε ≤ 1 / 4) (hb : 0 ≤ b) (hbε : b ≤ y + ε) :
    y ^ 3 + b ^ 3 ≤ ε := by
  have h1 : b ^ 3 ≤ (y + ε) ^ 3 := by gcongr
  have h2 : 3 * y ^ 2 + 3 * y * ε + ε ^ 2 ≤ 1 / 2 := by nlinarith
  nlinarith [pow_nonneg hy 3]

/-- One step of `piDivTwo` triples the number `q` of correct bits of `x`. -/
theorem abs_sub_pi_div_two_le_of_mem_roundOut {x : Dyadic} {C : Interval Dyadic} {prec q : ℕ}
    (hq : prec + 4 ≤ 3 * q) (hx : |π / 2 - x.toReal| ≤ (2 ^ q : ℝ)⁻¹) (hxC : Real.cos x.toReal ∈ C)
    (hC : (C.map Dyadic.toReal).IsOptimalUpTo {Real.cos x.toReal} (2 ^ (prec + 2))⁻¹) {z : ℝ}
    (hz : z ∈ roundOut (((Interval.singleton x).add C).add
      (.Icc (C.abs.pow 3).neg.lb (C.abs.pow 3).ub)) (prec + 1)) :
    |z - π / 2| ≤ (2 ^ prec : ℝ)⁻¹ := by
  -- `C = [l, u]` is within `ε = 2 ^ (-prec - 2)` of `cos x`, and `b` is the upper endpoint of
  -- `C.abs`.
  obtain ⟨l, u, rfl, hl, hu⟩ := hC.exists_eq_Icc
  obtain ⟨hlx, hxu⟩ := (mem_mk_coe _ l u).mp hxC
  obtain ⟨a, b, hab⟩ := exists_abs_Icc_eq_Icc l u
  obtain ⟨hb0, hb⟩ : 0 ≤ b.toReal ∧
      b.toReal ≤ |Real.cos x.toReal| + (2 ^ (prec + 2) : ℝ)⁻¹ := by
    obtain ⟨c, hc, hcb⟩ :=
      exists_abs_eq_of_mem_abs (toReal_ub_mem (abs_mem hxC) (congrArg Interval.ub hab))
    obtain ⟨hlc, hcu⟩ := (mem_mk_coe c l u).mp hc
    have : |c - Real.cos x.toReal| ≤ (2 ^ (prec + 2) : ℝ)⁻¹ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← hcb]
    exact ⟨abs_nonneg c, by linarith [abs_sub_abs_le_abs_sub c (Real.cos x.toReal)]⟩
  have hcube : |Real.cos x.toReal| ^ 3 + b.toReal ^ 3 ≤ (2 ^ (prec + 2) : ℝ)⁻¹ := by
    have hcos : |Real.cos x.toReal| ≤ (2 ^ q : ℝ)⁻¹ := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.abs_sin_le_abs.trans hx
    have h4 {n : ℕ} (hn : 2 ≤ n) : (2 ^ n : ℝ)⁻¹ ≤ 1 / 4 := by
      calc (2 ^ n : ℝ)⁻¹ ≤ (2 ^ 2 : ℝ)⁻¹ := by gcongr; exact one_le_two
        _ = 1 / 4 := by norm_num
    refine pow_three_add_pow_three_le (abs_nonneg _) (hcos.trans (h4 (by lia))) ?_ (h4 (by lia))
      hb0 hb
    calc 4 * |Real.cos x.toReal| ^ 3 ≤ 4 * (2 ^ q : ℝ)⁻¹ ^ 3 := by gcongr
      _ = 4 * (2 ^ (3 * q) : ℝ)⁻¹ := by rw [inv_pow, ← pow_mul, mul_comm q]
      _ ≤ 4 * (2 ^ (prec + 4) : ℝ)⁻¹ := by gcongr; exact one_le_two
      _ = (2 ^ (prec + 2) : ℝ)⁻¹ := by
        rw [pow_add _ _ 4, pow_add]
        field
  have hπ : |π / 2 - (x.toReal + Real.cos x.toReal)| ≤ |Real.cos x.toReal| ^ 3 :=
    Real.abs_pi_div_two_sub_add_cos_le
      (hx.trans (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))
  -- The enclosure is within `2 * ε` of `π / 2` before the last rounding, which adds `2 * ε`.
  have hin : ((Interval.singleton x).add (.Icc l u)).add
      (.Icc ((Interval.Icc (l : WithBot Dyadic) u).abs.pow 3).neg.lb
        ((Interval.Icc (l : WithBot Dyadic) u).abs.pow 3).ub) =
      Interval.Icc ↑(x + l + -(b ^ 3)) ↑(x + u + b ^ 3) := by
    rw [hab]
    rfl
  rw [hin] at hz
  obtain ⟨z', hz', hzz'⟩ := exists_abs_sub_lt_of_mem_roundOut
    (w := x.toReal + Real.cos x.toReal) ((mem_mk_coe _ _ _).mpr (by
      simp only [Dyadic.toReal_add, Dyadic.toReal_neg, Dyadic.toReal_pow]
      constructor <;> linarith [pow_nonneg hb0 3])) hz
  obtain ⟨hlz, hzu⟩ := (mem_mk_coe z' _ _).mp hz'
  simp only [Dyadic.toReal_add, Dyadic.toReal_neg, Dyadic.toReal_pow] at hlz hzu
  rw [pow_add, mul_inv] at hl hu hcube hzz'
  rw [abs_lt] at hzz'
  rw [abs_le] at hπ ⊢
  constructor <;> linarith

theorem piDivTwo_isOptimalUpTo (prec : ℕ) :
    ((piDivTwo prec).map Dyadic.toReal).IsOptimalUpTo {π / 2} (2 ^ prec)⁻¹ := by
  induction prec using piDivTwo.induct with | _ prec ih
  refine Interval.isOptimalUpTo_of_forall_exists_abs_sub_le (piDivTwo_mem prec)
    fun z hz ↦ ⟨_, rfl, ?_⟩
  rw [piDivTwo] at hz
  extract_lets x C E at hz
  -- The approximation `x` has at least `(prec + 4) / 3` correct bits.
  obtain ⟨q, hq, hx⟩ : ∃ q : ℕ, prec + 4 ≤ 3 * q ∧ |π / 2 - x.toReal| ≤ (2 ^ q : ℝ)⁻¹ := by
    by_cases hprec : 380 < prec
    · refine ⟨prec / 3 + 2, by lia, (abs_pi_div_two_sub_max_min_le _).trans ?_⟩
      obtain ⟨l, u, h, hl, -⟩ := (ih hprec).exists_eq_Icc
      have hl' := ((mem_mk_coe _ l u).mp (h ▸ piDivTwo_mem (prec / 3 + 2))).1
      rw [ite_eq_left hprec, h, Interval.Icc, WithBot.unbotD_coe,
        abs_of_nonneg (sub_nonneg.mpr hl')]
      exact sub_le_iff_le_add'.mpr hl
    · refine ⟨128, by lia, (abs_pi_div_two_sub_max_min_le _).trans ?_⟩
      rw [ite_eq_right hprec]
      simp only [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
      dyadic_interval [prec := 140]
  exact abs_sub_pi_div_two_le_of_mem_roundOut hq hx
    (cos_mem ((mem_mk_coe _ x x).mpr ⟨le_rfl, le_rfl⟩) _)
    (cos_isOptimalUpToPrec.isOptimalUpTo_singleton (Set.mem_univ _) _) hz

theorem pi_isOptimalUpTo (prec : ℕ) :
    ((pi prec).map Dyadic.toReal).IsOptimalUpTo {π} (2 ^ prec)⁻¹ := by
  obtain ⟨l, u, h, hl, hu⟩ := (piDivTwo_isOptimalUpTo (prec + 1)).exists_eq_Icc
  rw [pow_succ, mul_inv] at hl hu
  rw [pi, h, singleton_mul_eq_map (by decide), Interval.map_map]
  refine Interval.isOptimalUpTo_map_Icc _ ⟨_, rfl, ?_⟩ ⟨_, rfl, ?_⟩ <;>
    rw [Function.comp_apply, Dyadic.toReal_mul, Dyadic.toReal_ofNat] <;> linarith

end Inclusion.IntervalDyadicReal
