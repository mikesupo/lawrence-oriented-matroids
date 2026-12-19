/- A four-label example and an axiom failure detected by elimination. -/
import OMScore
set_option autoImplicit false
namespace SAIL.Lawrence.OM.Example

def triple (a b c : Nat) : Vec := fun j =>
  if j = a then some false else if j = b then some true else if j = c then some false else none

theorem alternating {a b c : Nat} (u : a < b) (v : b < c) (bnd : c ≤ 3) :
    circuits positive 2 3 (triple a b c) := by
  let x : Seq := fun i => if i=0 then (a,false) else if i=1 then (b,true) else (c,false)
  refine path_iff.mpr ⟨x,?_,?_,?_⟩
  · intro i hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl|rfl <;> simp [x,shade,positive,u,v]
  · intro i hi
    unfold x; split
    · simp; omega
    · split <;> simp <;> omega
  · intro j d
    constructor
    · intro eq
      unfold triple at eq
      split at eq
      next h => exact ⟨0,by decide,h.symm,Option.some.inj eq⟩
      next =>
        split at eq
        next h => exact ⟨1,by decide,h.symm,Option.some.inj eq⟩
        next =>
          split at eq
          next h => exact ⟨2,by decide,h.symm,Option.some.inj eq⟩
          next => contradiction
    · rintro ⟨i,hi,rfl,rfl⟩
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h with rfl|rfl|rfl <;>
        simp [x,triple,show b ≠ a by omega,show c ≠ a by omega,show c ≠ b by omega]

def X := triple 0 1 2
def Y := triple 1 2 3
def Z := triple 0 2 3
def C := circuits positive 2 3
theorem first : C X := alternating (by decide) (by decide) (by decide)
theorem next : C Y := alternating (by decide) (by decide) (by decide)
theorem result : C Z := alternating (by decide) (by decide) (by decide)

theorem distinct : X ≠ neg Y := by
  intro e
  have a := congrFun e 0
  contradiction

theorem worked :
    C X ∧ C Y ∧ X ≠ neg Y ∧ X 1 = some true ∧ Y 1 = some false ∧
    C Z ∧ Z 1 = none ∧ ∀ j b, Z j = some b → X j = some b ∨ Y j = some b := by
  refine ⟨first,next,distinct,rfl,rfl,result,rfl,?_⟩
  intro j b h
  unfold Z triple at h
  split at h
  next a => subst j; exact Or.inl h
  next =>
    split at h
    next a => subst j; exact Or.inr h
    next =>
      split at h
      next a => subst j; exact Or.inr h
      next => contradiction

/-- Retain only circuits that use label 1. This removes the opposite pair
    on {0,2,3}. The first three axioms still hold. -/
def incomplete (v : Vec) := C v ∧ Present v 1

theorem first_three :
    (¬ incomplete (fun _ => none)) ∧
    (∀ v, incomplete v → incomplete (neg v)) ∧
    (∀ v w, incomplete v → incomplete w → Sub v w → v = w ∨ v = neg w) := by
  refine ⟨fun h => (lawrence_axioms positive 2 3).C0 h.1,?_,
    fun _ _ h g inc => minimal h.1 g.1 inc⟩
  rintro v ⟨h,b,u⟩
  exact ⟨negative h,!b,by simp [neg,u]⟩

theorem fails_elimination : ¬ Axioms 3 incomplete := by
  intro bad
  have x : incomplete X := ⟨first,true,rfl⟩
  have y : incomplete Y := ⟨next,false,rfl⟩
  obtain ⟨w,⟨_,b,hb⟩,out,_⟩ := bad.C3 _ _ x y distinct 1 true rfl rfl
  rw [out] at hb
  contradiction

#print axioms worked
#print axioms first_three
#print axioms fails_elimination
end SAIL.Lawrence.OM.Example
