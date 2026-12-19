/- The score is invariant under every signed permutation carrying the circuits.
   The statement here applies at every rank and every flip budget. -/
import Choices
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long.Signed

variable {r t k : Nat} {A B : Matrix} {p : Perm t} {s : Mask}

theorem within {x : Labels} (h : Support x r t) (i : Nat) (u : i ≤ r) : x i ≤ t :=
  Nat.le_trans (label_le x h.1 u (Nat.le_refl _)) h.2

theorem twist_add (A : Matrix) (f g : Mask) :
    twist (twist A f) g = twist A (addMask f g) := by
  funext i j; simp [twist,addMask,Bool.xor_assoc]

theorem Maps.pull (h : Maps r p s A B) (f g : Mask)
    (rel : ∀ i, i ≤ t → g (p.f i) = (f i ^^ s i))
    (good : Neighborly (twist B g) r t k) : Neighborly (twist A f) r t k := by
  rw [neighborly_iff] at good ⊢
  intro u cost
  let v : Mask := fun j => u (p.g j)
  have cv : weight v (t+1) ≤ k := Nat.le_trans (perm_cost p u) cost
  have bound := good v cv
  rw [twist_add] at bound ⊢
  apply Nat.lt_of_not_ge
  intro fail
  obtain ⟨x,hx,b,hb⟩ := (greedy_circuit A r t _).mp fail
  obtain ⟨y,hy,q,c,hq⟩ := h x hx
  apply Nat.not_le_of_lt bound
  apply (greedy_circuit B r t _).mpr
  refine ⟨y,hy,b ^^ c,?_⟩
  intro j hj
  let i := q.g j
  have hi : i ≤ r := q.back j hj
  have e : j = q.f i := (q.fg j).symm
  obtain ⟨ey,es⟩ := hq i hi
  rw [e,es,ey,← hb i hi]
  simp only [addMask,v,rel (x i) (within hx i hi),p.gf]
  generalize sign A x r i = z
  generalize f (x i) = w
  generalize u (x i) = d
  generalize s (x i) = a
  cases z <;> cases w <;> cases d <;> cases a <;> cases c <;> rfl

theorem transport (h : Maps r p s A B) (k : Nat) (g : Mask)
    (good : Neighborly (twist B g) r t k) :
    Neighborly (twist A (push p.inv (unwind p s) g)) r t k := by
  apply h.pull _ g _ good
  intro i hi
  simp [push,Perm.inv,unwind,p.gf,hi]

noncomputable def accepts (A : Matrix) (r t k : Nat) (f : Mask) : Bool := by
  classical
  exact decide (Neighborly (twist A f) r t k)

theorem accepted (A : Matrix) (r t k : Nat) (f : Mask) :
    accepts A r t k f = true ↔ Neighborly (twist A f) r t k := by
  classical
  simp [accepts]

theorem counted (A : Matrix) (r t k : Nat) :
    count A r t k = cube (t+1) (fun f => (accepts A r t k f).toNat) := by
  classical
  unfold count
  apply congrArg (cube (t+1)); funext f
  by_cases e : Neighborly (twist A f) r t k <;> simp [accepts,e]

theorem Maps.count_le (h : Maps r p s A B) (k : Nat) :
    count B r t k ≤ count A r t k := by
  rw [counted,counted]
  apply cube_inject p.inv (unwind p s)
  intro g eg
  exact (accepted _ _ _ _ _).mpr (transport h k g ((accepted _ _ _ _ _).mp eg))

theorem Iso.score (h : Iso r t A B) (k : Nat) : count A r t k = count B r t k := by
  obtain ⟨_,_,forward,back⟩ := h
  exact Nat.le_antisymm (back.count_le k) (forward.count_le k)

theorem Iso.choices (h : Iso r t A B) :
    ∃ p : Perm t, ∃ s : Mask, ∀ k f,
      Neighborly (twist A f) r t k ↔ Neighborly (twist B (push p s f)) r t k := by
  obtain ⟨p,s,forward,back⟩ := h
  refine ⟨p,s,fun k f => ⟨fun old => ?_,forward.pull f _ (push_apply _ _ _)⟩⟩
  apply back.pull _ f _ old
  intro i hi
  simp [push,Perm.inv,unwind,hi]

#print axioms Iso.score
#print axioms Iso.choices
end SAIL.Lawrence.Finite.Long.Signed
