/- Clear the background on both sides of the one possible exceptional
   column. Each elementary change has an actual signed permutation. -/
import Initial
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long.Signed

variable {r t : Nat} {A B : Matrix}

def Match (r t : Nat) (A B : Matrix) : Prop :=
  ∀ i j, Pair r t i j → (D A i j ↔ D B i j)

theorem match_of_shape {P : Nat → Nat → Prop} (a : Shape r t A P) (b : Shape r t B P) :
    Match r t A B := fun i j p => (a i j p).trans (b i j p).symm

theorem match_turn (h : Match r t A B) :
    Match r t (turn r t A) (turn r t B) := by
  intro i j p
  rw [turn_defect A p,turn_defect B p]; exact h _ _ (turn_pair p)

theorem background (h : Match r t A B) (j : Nat) :
    ∃ b : Bool, ∀ i, Cell r t i j → (board A i j ^^ b) = board B i j := by
  let Z : Gap := fun i => board A i j ^^ board B i j
  have ok : constant (cfg r t) j Z = true := by
    apply (adjacent_flat _ _ _ _).mpr
    intro i p
    have e := h i j p
    unfold D at e
    unfold Z
    revert e
    generalize board A i j = a
    generalize board A (i+1) j = b
    generalize board B i j = c
    generalize board B (i+1) j = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  refine ⟨Z (lo (cfg r t) j),?_⟩
  intro i l
  obtain ⟨a,b⟩ := (cell_iff _ _ _ _).mp l
  rw [← (constant_iff _ _ _).mp ok i a b]
  simp [Z]

def reset (A : Matrix) (j : Nat) : Matrix :=
  fun i => integrate (fun k => if k < j then false else gaps A k i)

theorem reset_gap (A : Matrix) (j k i : Nat) :
    gaps (reset A j) k i = if k < j then false else gaps A k i :=
  congrFun (diff_integrate (fun l => if l < j then false else gaps A l i)) k

theorem reset_same {j : Nat} (h : ∀ i k, Cell r t i k → k < j → board A i k = false) :
    SameBoard A (reset A j) r t := by
  intro i k a b d
  by_cases q : k < j
  · rw [h i k ⟨a,b,d⟩ q]
    simp [board,reset_gap,q]
  · simp [board,reset_gap,q]

theorem reset_start (A : Matrix) (j : Nat) : EqualStart (reset A j) j := by
  have zero (i k : Nat) (u : k ≤ j) : reset A j i k = false := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have g := reset_gap A j k i
      rw [if_pos (show k < j by omega)] at g
      unfold gaps at g
      rw [ih (by omega),Bool.false_xor] at g
      exact g
  intro i l k a b; rw [zero _ _ a,zero _ _ b]

theorem switch {j : Nat} (u : j ≤ t)
    (clean : ∀ i k, Cell r t i k → k < j → board A i k = false) (b : Bool) :
    ∃ C, Iso r t A C ∧ ∀ i k, Cell r t i k →
      board C i k = (board A i k ^^ (b && decide (k=j))) := by
  cases b with
  | false => exact ⟨A,Iso.refl _ _ _,fun _ _ _ => by simp⟩
  | true =>
    have same := reset_same clean
    refine ⟨_,(same_iso same).trans (initial_iso r t u (reset_start A j)),?_⟩
    intro i k p
    rw [board_toggle,← same i k p.1 p.2.1 p.2.2,Bool.true_and]

/-- Copy the first m board columns from the target. Only its last copied
    column may be nonzero. Later columns keep their original bits. -/
theorem align (h : Match r t A B) (m : Nat) (u : m ≤ t)
    (clean : ∀ i j, Cell r t i j → j+1 < m → board B i j = false) :
    ∃ C, Iso r t A C ∧ ∀ i j, Cell r t i j →
      board C i j = if j < m then board B i j else board A i j := by
  induction m with
  | zero => exact ⟨A,Iso.refl _ _ _,fun _ _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨X,w,e⟩ := ih (by omega) (fun i j p v => clean i j p (by omega))
    have empty (i j : Nat) (p : Cell r t i j) (v : j < m) : board X i j = false := by
      rw [e i j p,if_pos v,clean i j p (by omega)]
    obtain ⟨b,q⟩ := background h m
    obtain ⟨Y,z,g⟩ := switch (by omega) empty b
    refine ⟨Y,w.trans z,?_⟩
    intro i j p
    rw [g i j p,e i j p]
    by_cases eq : j = m
    · subst j; simpa using q i p
    · by_cases l : j < m
      · simp [eq,l,show j < m+1 by omega]
      · simp [eq,l,show ¬j < m+1 by omega]

theorem cell_turn {i j : Nat} (p : Cell r t i j) : Cell r t (r-2-i) (t-1-j) := by
  unfold Cell at *; omega

theorem normalize_to (h : Match r t A B) (k : Nat) (u : k ≤ t)
    (sparse : ∀ i j, Cell r t i j → j+1 ≠ k → board B i j = false) : Iso r t A B := by
  obtain ⟨X,w,e⟩ := align h k u (fun i j p v => sparse i j p (by omega))
  have same : Match r t X B := by
    intro i j p
    have m : Cell r t i j := by unfold Pair at p; unfold Cell; omega
    have n : Cell r t (i+1) j := by unfold Pair at p; unfold Cell; omega
    unfold D
    rw [e i j m,e (i+1) j n]
    split
    · exact Iff.rfl
    · exact h i j p
  have empty (i j : Nat) (p : Cell r t i j) (v : j+1 < t-k) :
      board (turn r t B) i j = false := by
    rw [turn_cell _ p.1 (by unfold Cell at p; omega)]
    exact sparse _ _ (cell_turn p) (by omega)
  obtain ⟨Y,z,g⟩ := align (match_turn same) (t-k) (by omega) empty
  have yb : SameBoard Y (turn r t B) r t := by
    intro i j a b d
    have p : Cell r t i j := ⟨a,b,d⟩
    rw [g i j p]
    split
    · rfl
    · rw [turn_cell _ a (by omega),turn_cell _ a (by omega),e _ _ (cell_turn p),if_pos (by omega)]
  exact (((w.trans (reversal r t X)).trans z).trans (same_iso yb)).trans (reversal r t B).symm

#print axioms normalize_to
end SAIL.Lawrence.Finite.Long.Signed
