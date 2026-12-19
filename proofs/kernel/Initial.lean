/- Reverse labels 0 through j when their columns are identical. Applying the
   row parity to those columns toggles exactly gap j of the active board. -/
import Mirror
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long.Signed

variable {r t j v : Nat} {A : Matrix} {x : Labels}

def EqualStart (A : Matrix) (j : Nat) : Prop :=
  ∀ i l m, l ≤ j → m ≤ j → A i l = A i m

def toggle (A : Matrix) (j : Nat) : Matrix :=
  fun i k => if k ≤ j then A i k ^^ parity i else A i k

theorem untoggle (A : Matrix) (j : Nat) : toggle (toggle A j) j = A := by
  funext i k; by_cases h : k ≤ j <;> simp [toggle,h]

theorem equal_toggle (h : EqualStart A j) : EqualStart (toggle A j) j := by
  intro i l m a b; simp [toggle,a,b,h i l m a b]

theorem alternate (h : EqualStart A j) (f : Mask) (old : Crosses (twist A f) x r)
    (u : v ≤ r+1) (part : ∀ i, i ≤ r → (x i < j+1 ↔ i < v)) (i : Nat) (a : i < v) :
    f (x i) = (f (x 0) ^^ parity i) := by
  induction i with
  | zero => simp [parity]
  | succ i ih =>
    have e := old i (by omega)
    have l := (part i (by omega)).mpr (by omega)
    have m := (part (i+1) (by omega)).mpr a
    have ne : f (x i) ≠ f (x (i+1)) := by
      intro eq
      apply e
      simp only [twist,h i (x i) (x (i+1)) (by omega) (by omega),eq]
    rw [ih (by omega)] at ne
    rw [parity]
    generalize f (x 0) = b at *
    generalize parity i = d at *
    generalize f (x (i+1)) = c at *
    cases b <;> cases c <;> cases d <;> simp_all

theorem initial_map (r t : Nat) (bound : j ≤ t) (h : EqualStart A j) :
    Maps r (reflection t (j+1) (by omega)) off A (toggle A j) := by
  apply from_cross
  intro x hx
  obtain ⟨v,u,part⟩ := split_support hx (j+1)
  let y := reflected x (j+1) v
  have hy : Support y r t := reflect_support hx (by omega) u part
  refine ⟨y,hy,reflection r v u,fun i _ => match_pos _ _ _ _,?_⟩
  intro f g e old i hi
  have move (z : Nat) (a : z ≤ r) : g (y z) = f (x (mirror v z)) := by
    have b := e (mirror v z) ((reflection r v u).inside z a)
    change g (y (mirror v (mirror v z))) = _ at b
    simpa [twice,off] using b
  have inside (z : Nat) (a : z < v) : y z ≤ j := by
    have k := (part (mirror v z) (by unfold mirror; split <;> omega)).mpr (by unfold mirror; split <;> omega)
    unfold y reflected; rw [mirror,if_pos k]; omega
  have outside (z : Nat) (a : v ≤ z) (b : z ≤ r) :
      twist (toggle A j) g i (y z) = twist A f i (x z) := by
    have k : j < x z := by have := part z b; omega
    have m : mirror v z = z := by simp [mirror,show ¬z<v by omega]
    have n : y z = x z := by simp [y,reflected,m,show mirror (j+1) (x z) = x z by
                                    simp [mirror,show ¬x z<j+1 by omega]]
    rw [twist,move z b,m,n,twist,toggle,if_neg (by omega)]
  by_cases l : i < v
  · by_cases m : i+1 < v
    · have k : mirror v (i+1)+1 = mirror v i := by
        simp only [mirror,if_pos l,if_pos m]; omega
      have a : mirror v i < v := by unfold mirror; split <;> omega
      have x₀ := (part (mirror v (i+1)) (by omega)).mpr (by omega)
      have x₁ := (part (mirror v i) (by omega)).mpr a
      have ne : f (x (mirror v (i+1))) ≠ f (x (mirror v i)) := by
        intro eq
        apply old (mirror v (i+1)) (by omega)
        rw [k]
        simp only [twist,h _ (x (mirror v (i+1))) (x (mirror v i)) (by omega) (by omega),eq]
      rw [twist,twist,move i (by omega),move (i+1) hi,toggle,toggle,if_pos (inside i l),
        if_pos (inside (i+1) m),h i (y i) (y (i+1)) (inside i l) (inside (i+1) m)]
      simpa using Ne.symm ne
    · have first : mirror v i = 0 := by simp only [mirror,if_pos l]; omega
      have z : x i ≤ j := Nat.le_of_lt_succ ((part i (by omega)).mpr l)
      rw [outside _ (by omega) hi,twist,move i (by omega),first,toggle,if_pos (inside i l),
        h i (y i) (x i) (inside i l) z,Bool.xor_assoc,Bool.xor_comm (parity i) (f (x 0)),
        ← alternate h f old u part i l]
      exact old i hi
  · rw [outside _ (by omega) (by omega),outside _ (by omega) hi]
    exact old i hi

theorem initial_iso (r t : Nat) (bound : j ≤ t) (h : EqualStart A j) :
    Iso r t A (toggle A j) := by
  have back := initial_map r t bound (equal_toggle h)
  rw [untoggle] at back
  exact ⟨_,_,initial_map r t bound h,back⟩

theorem gap_toggle (A : Matrix) (j i k : Nat) :
    gaps (toggle A j) k i = (gaps A k i ^^ (parity i && decide (k=j))) := by
  unfold gaps toggle
  by_cases m : k = j
  · subst k; rw [if_pos (Nat.le_refl j),if_neg (by omega),decide_eq_true (rfl : j=j),Bool.and_true]; simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  · have e : (k+1 ≤ j) = (k ≤ j) := propext (by omega)
    by_cases a : k ≤ j <;> simp [e,a,m,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem board_toggle (A : Matrix) (j i k : Nat) :
    board (toggle A j) i k = (board A i k ^^ decide (k=j)) := by
  unfold board; rw [gap_toggle,gap_toggle,parity]
  generalize gaps A k i = a
  generalize gaps A k (i+1) = b
  generalize parity i = z
  by_cases c : k = j <;> cases a <;> cases b <;> cases z <;> simp [c]

#print axioms initial_iso
#print axioms board_toggle
end SAIL.Lawrence.Finite.Long.Signed
