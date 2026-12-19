/- Small examples checked without the full finite sweep. -/
import Classes
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long.Signed

/-- At rank 6 on nine labels reverse 0,1,2,3 and change the sign of label 8.
    The resulting matrix has both active bits of gap 3 switched on. -/
def demo : Matrix := twist (toggle positive 3) (fun i => decide (i = 8))

theorem demo_iso : Iso 6 8 positive demo :=
  (initial_iso 6 8 (j:=3) (by decide) (A:=positive) (fun _ _ _ _ _ => rfl)).trans
    (reorient _ _ _ _)

theorem demo_fixed_impossible : ¬ Reorientation 6 8 positive demo := by
  intro eq
  have bad := board_iff.mpr eq 1 3 (by decide) (by decide) (by decide)
  have ne : board positive 1 3 ≠ board demo 1 3 := by decide +kernel
  exact ne bad

theorem both_sides : Iso 6 8 (oneCell 2 3) (oneCell 2 4) := by
  have shape : Shape 6 8 (oneCell 2 4) (R 6 8) := by
    intro i j p
    have bit (k : Nat) : board (oneCell 2 4) k j = decide (k=2 ∧ j=4) := by
      apply Bool.eq_iff_iff.mpr; rw [oneCell_board,decide_eq_true_eq]
    unfold D
    rw [bit,bit]
    unfold Pair at p
    by_cases a : j = 4
    · have v : i = 2 ∨ i = 3 := by omega
      rcases v with rfl|rfl <;> subst j <;> unfold R <;> decide
    · simp [R,a]
  exact (single_to_standard (by decide) (by decide) (.inr shape)).symm

theorem demo_distinct : ¬ Iso 6 8 demo (oneCell 2 4) := by
  intro eq
  have wrong := (demo_iso.trans eq).score 2
  rw [six_positive,six_right] at wrong
  contradiction

#print axioms demo_iso
#print axioms demo_fixed_impossible
#print axioms both_sides
#print axioms demo_distinct
end SAIL.Lawrence.Finite.Long.Signed
