/- Exact criterion for reorientation when the given label order is fixed. -/
import Preserve
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long.Signed

variable {r t : Nat} {A B : Matrix} {s : Mask}

theorem spaced {x : Labels} (h : Support x r t) (i j : Nat) (le : i ≤ j) (b : j ≤ r) :
    x i + (j-i) ≤ x j := by
  induction j with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; simp
    have := ih (by omega) (by omega)
    have := h.1 j b
    omega

theorem span {x : Labels} (h : Support x r t) {i : Nat} (a : i < r) :
    i ≤ x i ∧ x i < x (i+1) ∧ r + x (i+1) ≤ t + i + 1 := by
  have lo := spaced h 0 i (by omega) (by omega)
  have hi := spaced h (i+1) r a (Nat.le_refl _)
  have := h.2
  exact ⟨by omega,h.1 i a,by omega⟩

theorem gap_span (A B : Matrix) (i l u : Nat) (a : l ≤ u)
    (e : ∀ j, l ≤ j → j < u → gaps A j i = gaps B j i) :
    (A i l ^^ A i u) = (B i l ^^ B i u) := by
  induction u with
  | zero => have : l = 0 := by omega
            simp [this]
  | succ u ih =>
    by_cases m : l = u+1
    · simp [m]
    have p := ih (by omega) (by intro j hu hj; exact e j hu (by omega))
    have q := e u (by omega) (by omega)
    unfold gaps at q
    have add (a b c : Bool) : (a ^^ c) = ((a ^^ b) ^^ (b ^^ c)) := by decide +revert
    rw [add (A i l) (A i u),add (B i l) (B i u),p,q]

theorem agree_maps (h : Agree (twist A s) B r t) :
    Maps r (Perm.unit t) s A B := by
  apply from_cross
  intro x hx
  refine ⟨x,hx,Perm.unit r,fun _ _ => rfl,?_⟩
  intro f g e cross i hi
  have eq := gap_span (twist A s) B i (x i) (x (i+1)) (Nat.le_of_lt (hx.1 i hi)) (by
    intro j a b
    have := span hx hi
    apply h
    unfold Active; omega)
  have a : g (x i) = (f (x i) ^^ s (x i)) := e i (by omega)
  have b : g (x (i+1)) = (f (x (i+1)) ^^ s (x (i+1))) := e (i+1) hi
  have ne := cross i hi
  unfold twist at *
  rw [a,b]
  have key (l m n o f g x y : Bool) (p : ((l ^^ x) ^^ (m ^^ y)) = (n ^^ o))
      (q : (l ^^ f) ≠ (m ^^ g)) : (n ^^ (f ^^ x)) ≠ (o ^^ (g ^^ y)) := by
    revert p q; decide +revert
  exact key _ _ _ _ _ _ _ _ eq ne

def Reorientation (r t : Nat) (A B : Matrix) :=
  ∃ s, Maps r (Perm.unit t) s A B ∧ Maps r (Perm.unit t) s B A

theorem ordered_of_board (h : SameBoard A B r t) : Reorientation r t A B := by
  let s := integrate (offsets A B r t)
  have u : Agree (twist A s) B r t := same_board_shift h
  refine ⟨s,agree_maps u,agree_maps ?_⟩
  intro j i a
  have v := u j i a
  rw [gap_twist] at v ⊢
  unfold input at *
  rw [← v]; simp

theorem fixed_positions {x y : Labels} (hx : Support x r t) (hy : Support y r t)
    (q : Perm r) (m : ∀ i, i ≤ r → y (q.f i) = x i) :
    ∀ i, i ≤ r → q.f i = i := by
  have st (i : Nat) (a : i < r) : q.f i < q.f (i+1) := by
    apply Nat.lt_of_not_ge
    intro e
    have v := label_le y hy.1 e (q.inside i (by omega))
    rw [m i (by omega),m _ a] at v
    exact Nat.not_le_of_lt (hx.1 i a) v
  have w : Support q.f r r := ⟨st,q.inside r (Nat.le_refl _)⟩
  intro i hi
  have := spaced w 0 i (by omega) hi
  have := spaced w i r hi (by omega)
  have := w.2; omega

theorem gap_from_map (h : Maps r (Perm.unit t) s A B) (j i : Nat) (act : Active r t j i) :
    (gaps A j i ^^ diff s j) = gaps B j i := by
  unfold Active at act
  let x : Labels := fun k => j-i+k
  have hx : Support x r t := ⟨fun k _ => Nat.lt_succ_self _,by unfold x; omega⟩
  obtain ⟨y,hy,q,c,e⟩ := h x hx
  have pos := fixed_positions hx hy q (fun l hl => (e l hl).1)
  have same (k : Nat) (b : k ≤ r) : y k = x k ∧ sign B y r k = (sign A x r k ^^ s (x k) ^^ c) := by
    have a := e k b; rw [pos k b] at a; exact a
  have hi : i < r := by omega
  have u := adjacent A x r i hi
  have v := adjacent B y r i hi
  obtain ⟨u₀,u₁⟩ := same i (by omega)
  obtain ⟨v₀,v₁⟩ := same (i+1) hi
  rw [u₁,v₁,u₀,v₀] at v
  have eq : x i = j := by unfold x; omega
  have eq' : x (i+1) = j+1 := by unfold x; omega
  rw [eq,eq'] at u v
  have key (a b x y z d w : Bool) (m : (a ^^ b) = !x)
      (n : (a ^^ z ^^ w ^^ (b ^^ d ^^ w)) = !y) : (x ^^ (z ^^ d)) = y := by
    revert m n; decide +revert
  exact key _ _ _ _ _ _ _ u v

theorem board_iff : SameBoard A B r t ↔ Reorientation r t A B := by
  refine ⟨ordered_of_board,?_⟩
  rintro ⟨s,h,_⟩ i j a b c
  unfold board
  rw [← gap_from_map h j i (by unfold Active; omega),
      ← gap_from_map h j (i+1) (by unfold Active; omega)]
  generalize gaps A j i = l
  generalize gaps A j (i+1) = m
  generalize diff s j = z
  cases l <;> cases m <;> cases z <;> rfl

theorem same_iso (h : SameBoard A B r t) : Iso r t A B := by
  obtain ⟨s,u,v⟩ := ordered_of_board h
  exact ⟨Perm.unit t,s,u,v⟩

theorem reorient (r t : Nat) (A : Matrix) (s : Mask) : Iso r t A (twist A s) := by
  apply same_iso
  intro i j _ _ _
  unfold board
  rw [gap_twist]
  unfold input
  generalize gaps A j i = a
  generalize gaps A j (i+1) = b
  generalize diff s j = c
  cases a <;> cases b <;> cases c <;> rfl

#print axioms board_iff
#print axioms reorient
end SAIL.Lawrence.Finite.Long.Signed
