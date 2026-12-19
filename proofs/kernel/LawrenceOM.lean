/- Abstract circuit axioms, including unrestricted weak elimination. -/
import Eliminate
import Circuits
set_option autoImplicit false
namespace SAIL.Lawrence.OM
variable {A : Matrix} {r t e : Nat} {b : Bool} {v w : Vec}

theorem eliminate (h : circuits A r t v) (u : circuits A r t w) (ne : v ≠ neg w)
    (pos : v e = some b) (negw : w e = some (!b)) :
    ∃ z, circuits A r t z ∧ z e = none ∧ ∀ j a, z j = some a → v j = some a ∨ w j = some a := by
  obtain ⟨x,px,bx,gx⟩ := path_iff.mp h
  obtain ⟨y,py,yb,gy⟩ := path_iff.mp u
  obtain ⟨i,a,ei,si⟩ := (gx _ _).mp pos
  obtain ⟨j,c,ej,sj⟩ := (gy _ _).mp negw
  have diff : ∃ m, m ≤ r ∧ (x m).1 ≠ (y m).1 := by
    apply Classical.byContradiction
    intro no
    have sub : Sub v w := by
      rintro k ⟨d,q⟩
      obtain ⟨m,hm,l,_⟩ := (gx _ _).mp q
      have eq : (x m).1 = (y m).1 := Classical.byContradiction (fun n => no ⟨m,hm,n⟩)
      rw [← l,eq]
      exact ⟨_,gy.atPos hm⟩
    rcases minimal h u sub with eq|eq
    · rw [eq,negw] at pos; cases b <;> contradiction
    · exact ne eq
  have vx (m : Nat) (hm : m ≤ r) (nm : m ≠ i) : Removed v w e (x m) :=
    ⟨fun eq => nm (px.inj hm a (eq.trans ei.symm)),Or.inl (gx.atPos hm)⟩
  have vy (m : Nat) (hm : m ≤ r) (nm : m ≠ j) : Removed v w e (y m) :=
    ⟨fun eq => nm (py.inj hm c (eq.trans ej.symm)),Or.inr (gy.atPos hm)⟩
  obtain ⟨q,pq,allowed⟩ := path_elimination px py a c (ei.trans ej.symm)
    (by rw [si,sj]; cases b <;> decide) vx vy bx yb diff
  obtain ⟨z,gz⟩ := has_graph pq
  have bq (m : Nat) (hm : m ≤ r) : (q m).1 ≤ t := by
    rcases (allowed m hm).2 with f|f
    · exact inside h ⟨_,f⟩
    · exact inside u ⟨_,f⟩
  refine ⟨z,path_iff.mpr ⟨q,pq,bq,gz⟩,?_,?_⟩
  · cases l : z e with
    | none => rfl
    | some s =>
      obtain ⟨m,hm,le,_⟩ := (gz _ _).mp l
      exact False.elim ((allowed m hm).1 le)
  · intro k d f
    obtain ⟨m,hm,l,s⟩ := (gz _ _).mp f
    rw [← l,← s]
    exact (allowed m hm).2

theorem lawrence_axioms (A : Matrix) (r t : Nat) : Axioms t (circuits A r t) where
  ground := by
    intro v h j high
    cases a : v j with
    | none => rfl
    | some b => exact False.elim (Nat.not_lt_of_ge (inside h ⟨_,a⟩) high)
  C0 := by
    intro h
    obtain ⟨l,_,b,g⟩ := h
    have eq := g.atPos (Nat.zero_le _)
    contradiction
  C1 := fun _ h => negative h
  C2 := fun _ _ h u sub => minimal h u sub
  C3 := fun _ _ h u ne _ _ a b => eliminate h u ne a b

def lawrence (A : Matrix) (r t : Nat) : OrientedMatroid t :=
  ⟨circuits A r t,lawrence_axioms A r t⟩

#print axioms path_iff
#print axioms minimal
#print axioms eliminate
#print axioms lawrence_axioms
end SAIL.Lawrence.OM
