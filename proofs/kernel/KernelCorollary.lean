import Extremal
import Kernel
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Kernel

theorem small_extrema (r n : Nat) (scope : inScope r n) (small : r ≤ 8) :
    Extremal r n (scoreOf r n positive) (scoreOf r n positive - delta r) :=
  relative_to_alternating r n (small_grid r n scope small)

theorem first_extrema : Extremal 6 9 18 14 :=
  in_paper_units 6 9 R6.N9.base

theorem no_sixteen (A : Matrix) : scoreOf 6 9 A ≠ 16 := by
  intro eq
  have h := first_extrema.noIntermediate A (by omega)
  omega

#print axioms small_extrema
#print axioms first_extrema
#print axioms no_sixteen
end SAIL.Lawrence.Finite.Kernel
