import Grid
set_option autoImplicit false
namespace SAIL.Lawrence.Finite
/-- The only use of Lean's native evaluation in the finite-grid proof. -/
theorem ran : sweep = true := by native_decide
theorem grid_census (r n : Nat) (bounds : inScope r n) :
    Verified (mk r n) := sweep_sound ran r n bounds
#print axioms grid_census
end SAIL.Lawrence.Finite
