import Mathlib.Data.Nat.Prime.Infinite
import problems.calibration_euclid.Statement

namespace CalibrationEuclid

theorem target_proof : TargetProp :=
  fun n => Nat.exists_infinite_primes n

end CalibrationEuclid
