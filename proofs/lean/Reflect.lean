import Realize
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

theorem turn_cell {r t i j : Nat} (A : Matrix) (a : i+1 < r) (b : j < t) :
    board (turn r t A) i j = board A (r-2-i) (t-1-j) := by
  unfold board gaps turn
  rw [show r-1-(i+1)=r-2-i by omega,show r-1-i=r-2-i+1 by omega,
    show t-(j+1)=t-1-j by omega,show t-j=t-1-j+1 by omega]
  simp only [Bool.xor_comm,Bool.xor_left_comm,Bool.xor_assoc]

theorem turn_pair {r t i j : Nat} (p : Pair r t i j) : Pair r t (r-3-i) (t-1-j) := by
  unfold Pair at *; omega

theorem turn_defect {r t i j : Nat} (A : Matrix) (p : Pair r t i j) :
    D (turn r t A) i j ↔ D A (r-3-i) (t-1-j) := by
  unfold Pair at p
  unfold D
  rw [turn_cell _ (by omega) (by omega),turn_cell _ (by omega) (by omega),
    show r-2-(i+1)=r-3-i by omega,show r-2-i=r-3-i+1 by omega]
  exact ne_comm

theorem to_turn {r t i j : Nat} {A : Matrix} (p : Pair r t i j) (h : D A i j) :
    D (turn r t A) (r-3-i) (t-1-j) := by
  rw [turn_defect _ (turn_pair p)]
  unfold Pair at p
  rwa [Nat.sub_sub_self (by omega),Nat.sub_sub_self (by omega)]

theorem far_turn {r t : Nat} {A : Matrix} (s : Shape r t A (R r t)) :
    Shape r t (turn r t A) (N r) := by
  intro i j p
  rw [turn_defect A p,s _ _ (turn_pair p)]
  unfold Pair at p
  by_cases e : r = 6 <;> simp [R,N,e] <;> omega

theorem single_score {r t : Nat} {A : Matrix}
    (a : 6 ≤ r) (b : r ≤ 17) (u : start r ≤ t) (s : Single r t A) :
    F r t A + delta r = M r t := by
  rcases s with h|h
  · exact near_score a b u h
  · rw [← F_turn r t A]; exact near_score a b u (far_turn h)

theorem witness_shape {r t : Nat} (a : 6 ≤ r) (_g : r+2 ≤ t) :
    Shape r t (oneCell (nearRow r) (nearCol r)) (N r) := by
  intro i j p
  have bit (k : Nat) : board (oneCell (nearRow r) (nearCol r)) k j =
      decide (k = nearRow r ∧ j = nearCol r) := by
    apply Bool.eq_iff_iff.mpr; rw [oneCell_board,decide_eq_true_eq]
  have c (x y : Prop) [Decidable x] [Decidable y] :
      (decide x ≠ decide y) ↔ (x ∧ ¬ y) ∨ (y ∧ ¬ x) := by
    by_cases h : x <;> by_cases k : y <;> simp [h,k]
  unfold D
  rw [bit,bit,c]
  unfold Pair at p
  by_cases e : r = 6 <;> simp [nearRow,nearCol,N,e] <;> omega

theorem occurs {r t : Nat} (a : 6 ≤ r) (_g : r+2 ≤ t) :
    ∃ A, Single r t A := ⟨_,Or.inl (witness_shape a _g)⟩

theorem surviving {r t i j : Nat} (big : r+2 ≤ t) (p : Pair r (t+1) i j) :
    Pair r t i j ∨ Pair r t (r-3-i) (t-j) := by
  unfold Pair at *
  omega

theorem split_defect {r t : Nat} {A : Matrix} (big : r+2 ≤ t) (bad : ¬ Flat r (t+1) A) :
    ¬ Flat r t A ∨ ¬ Flat r t (turn r (t+1) A) := by
  obtain ⟨i,j,p,d⟩ := not_flat bad
  rcases surviving big p with e|e
  · exact Or.inl (fun h => h i j e d)
  · exact Or.inr (fun h => h _ _ e (to_turn p d))
end SAIL.Lawrence.Finite.Long
