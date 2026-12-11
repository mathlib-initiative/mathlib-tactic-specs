import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Dyadic

/-! # Lemmas on `Dyadic.toReal` used by the specifications -/

namespace Inclusion.IntervalDyadicReal.Dyadic

theorem toReal_ofIntWithPrec_nat (n : ℤ) (prec : ℕ) :
    toReal (Dyadic.ofIntWithPrec n prec) = n / 2 ^ prec := by
  simp [toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, div_eq_mul_inv]

end Inclusion.IntervalDyadicReal.Dyadic
