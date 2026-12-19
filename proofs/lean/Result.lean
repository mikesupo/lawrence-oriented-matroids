import Statement
import Structure
import Sweep
set_option autoImplicit false
namespace SAIL.Lawrence.Finite
theorem finite_result (r n : Nat) (bounds : inScope r n) : Result r n :=
  conclude r n bounds (grid_census r n bounds)

theorem largest_grid_point : Result 17 31 := finite_result 17 31 (by unfold inScope; omega)

theorem finite_shapes (r n : Nat) (bounds : inScope r n) (A : Matrix) :
    (count A r (n-1) 2 = 2*alt r n ↔ UniformBoard (mk r n) A) ∧
    (count A r (n-1) 2 = 2*alt r n - delta r ↔ SingleChange (mk r n) A) :=
  geometric r n (finite_result r n bounds) A

#print axioms finite_shapes
#print axioms finite_result
#print axioms largest_grid_point
end SAIL.Lawrence.Finite
