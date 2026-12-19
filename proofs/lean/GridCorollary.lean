import Extremal
import Result
set_option autoImplicit false
namespace SAIL.Lawrence.Finite

theorem finite_extrema (r n : Nat) (scope : inScope r n) :
    Extremal r n (scoreOf r n positive) (scoreOf r n positive - delta r) :=
  relative_to_alternating r n (finite_result r n scope)

theorem largest_extrema : Extremal 17 31 388259254 388259072 := by
  have h := in_paper_units 17 31 largest_grid_point
  have a : 2 * alt 17 31 = 388259254 := by decide +kernel
  have b : 388259254 - delta 17 = 388259072 := by decide +kernel
  rwa [a,b] at h

#print axioms finite_extrema
#print axioms largest_extrema
end SAIL.Lawrence.Finite
