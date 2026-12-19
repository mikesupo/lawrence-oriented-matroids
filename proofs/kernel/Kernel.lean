/- No import of Sweep or Result. No native evaluation. -/
import Structure
import Case6x9
import Case6x10
import Case7x10
import Case7x11
import Case7x12
import Case8x11
import Case8x12
import Case8x13
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Kernel

theorem small_grid (r n : Nat) (scope : inScope r n) (h : r ≤ 8) : Result r n := by
  unfold inScope at scope
  have eq : r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases eq with rfl | rfl | rfl
  · have hn : n = 9 ∨ n = 10 := by omega
    rcases hn with rfl | rfl
    · exact R6.N9.base
    · exact R6.N10.base
  · have hn : n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases hn with rfl | rfl | rfl
    · exact R7.N10.base
    · exact R7.N11.base
    · exact R7.N12.base
  · have hn : n = 11 ∨ n = 12 ∨ n = 13 := by omega
    rcases hn with rfl | rfl | rfl
    · exact R8.N11.base
    · exact R8.N12.base
    · exact R8.N13.base

theorem small_shapes (r n : Nat) (scope : inScope r n) (h : r ≤ 8) (A : Matrix) :
    (count A r (n-1) 2 = 2*alt r n ↔ UniformBoard (mk r n) A) ∧
    (count A r (n-1) 2 = 2*alt r n - delta r ↔ SingleChange (mk r n) A) :=
  geometric r n (small_grid r n scope h) A

#print axioms small_grid
#print axioms small_shapes
end SAIL.Lawrence.Finite.Kernel
