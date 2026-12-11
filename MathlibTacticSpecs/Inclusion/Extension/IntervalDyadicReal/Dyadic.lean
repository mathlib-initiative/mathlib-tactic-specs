import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Dyadic

/-! # Lemmas on `Dyadic.toReal` used by the specifications -/

namespace Inclusion.IntervalDyadicReal.Dyadic

@[simp] theorem toReal_neg (a : Dyadic) : toReal (-a) = -toReal a := by simp [toReal]

@[simp] theorem toReal_sub (a b : Dyadic) : toReal (a - b) = toReal a - toReal b := by simp [toReal]

@[simp] theorem toReal_one : toReal 1 = 1 := by simp [toReal]

theorem toReal_max (a b : Dyadic) : toReal (max a b) = max (toReal a) (toReal b) :=
  toRealOrderEmbedding.monotone.map_max

theorem toReal_min (a b : Dyadic) : toReal (min a b) = min (toReal a) (toReal b) :=
  toRealOrderEmbedding.monotone.map_min

theorem toReal_step_nat (prec : ℕ) : toReal (step prec) = (2 ^ prec : ℝ)⁻¹ := by
  rw [toReal, toRat_step_real, zpow_natCast, one_div, inv_pow]

theorem toReal_ofIntWithPrec_nat (n : ℤ) (prec : ℕ) :
    toReal (Dyadic.ofIntWithPrec n prec) = n / 2 ^ prec := by
  simp [toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, div_eq_mul_inv]

end Inclusion.IntervalDyadicReal.Dyadic
