/- Any bijection of the finite ground set is covered by Perm. -/
import Classes
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long.Signed

/-- A finite bijection and its inverse, with no requirements on their
    values outside the ground set. -/
theorem lift_bijection (t : Nat) (f g : Nat → Nat)
    (a : ∀ i, i ≤ t → f i ≤ t) (b : ∀ i, i ≤ t → g i ≤ t)
    (l : ∀ i, i ≤ t → g (f i) = i) (h : ∀ i, i ≤ t → f (g i) = i) :
    ∃ p : Perm t, (∀ i, i ≤ t → p.f i = f i ∧ p.g i = g i) ∧
      (∀ i, t < i → p.f i = i ∧ p.g i = i) := by
  let u := fun i => if i ≤ t then f i else i
  let v := fun i => if i ≤ t then g i else i
  have x (i : Nat) : v (u i) = i := by
    by_cases c : i ≤ t
    · simp only [u,v,if_pos c,if_pos (a i c),l i c]
    · simp [u,v,c]
  have y (i : Nat) : u (v i) = i := by
    by_cases c : i ≤ t
    · simp only [u,v,if_pos c,if_pos (b i c),h i c]
    · simp [u,v,c]
  refine ⟨⟨u,v,x,y,fun i e => by simpa [u,e] using a i e,
    fun i e => by simpa [v,e] using b i e⟩,?_,?_⟩
  · intro i c; simp [u,v,c]
  · intro i c; simp [u,v,show ¬i ≤ t by omega]

/-- The earlier catalog represents exactly the classes under reorientation
    alone. Its size therefore counts these classes in fixed label order. -/
theorem ordered_catalog (r t : Nat) :
    (∀ A, rep r t A ∈ catalog r t) ∧
    (∀ A B, rep r t A = rep r t B ↔ Reorientation r t A B) ∧
    (∀ l, l ∈ catalog r t → rep r t (realize l) = l) ∧
    (catalog r t).Nodup :=
  ⟨mem_rep r t,fun A B => (rep_eq r t A B).trans board_iff,fun _ h => rep_id h,no_duplicates _ _⟩

#print axioms lift_bijection
#print axioms ordered_catalog
end SAIL.Lawrence.Finite.Long.Signed
