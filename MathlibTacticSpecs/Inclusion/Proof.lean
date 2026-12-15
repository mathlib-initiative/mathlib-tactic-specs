import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Cos
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Division
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Exp
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Log
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Pi
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Sin
import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Sqrt

/-!
# The specification of the `dyadic_interval` operations holds
-/

namespace Inclusion.IntervalDyadicReal

theorem spec : Spec where
  div := div_isOptimalUpToPrec₂
  inv := inv_isOptimalUpToPrec
  sqrt := sqrt_isOptimalUpToPrec
  log := log_isOptimalUpToPrec
  exp := exp_isOptimalUpToPrec
  cos := cos_isOptimalUpToPrec
  sin := sin_isOptimalUpToPrec
  piDivTwo := isOptimalUpToPrec_const piDivTwo_isOptimalUpTo
  pi := isOptimalUpToPrec_const pi_isOptimalUpTo
  rat x := isOptimalUpToPrec_const (rat_isOptimalUpTo x)
  scientific m s e := isOptimalUpToPrec_const (scientific_isOptimalUpTo m s e)

end Inclusion.IntervalDyadicReal
