import MathlibTacticSpecs.Inclusion.Extension.IntervalDyadicReal.Sqrt

/-!
# The specification of the `dyadic_interval` operations holds
-/

namespace Inclusion.IntervalDyadicReal

theorem spec : Spec where
  sqrt := sqrt_isOptimalUpToPrecOn

end Inclusion.IntervalDyadicReal
