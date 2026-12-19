/-
S.A.I.L. Research · Michael S. Moniz · Equivalence supplement 0.4
The ground set is 0,...,t, where n=t+1. A signed permutation uses
one label bijection and one reorientation mask for the entire object.
-/
import Formula
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long.Signed

/-- The permutation is arbitrary on 0,...,m. Its action beyond m is irrelevant.
    Every permutation of this interval extends by the identity. -/
structure Perm (m : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  gf : ∀ i, g (f i) = i
  fg : ∀ i, f (g i) = i
  inside : ∀ i, i ≤ m → f i ≤ m
  back : ∀ i, i ≤ m → g i ≤ m

variable {r t : Nat} {A B C : Matrix}
def Perm.unit (m : Nat) : Perm m :=
  ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ h => h,fun _ h => h⟩
def Perm.inv (p : Perm t) : Perm t :=
  ⟨p.g,p.f,p.fg,p.gf,p.back,p.inside⟩
def Perm.thenP (p q : Perm t) : Perm t :=
  ⟨fun i => q.f (p.f i),fun i => p.g (q.g i),
    fun i => by simp only [q.gf,p.gf],fun i => by simp only [p.fg,q.fg],
    fun i hi => q.inside _ (p.inside i hi),fun i hi => p.back _ (q.back i hi)⟩

/-- Give the image of each circuit in increasing label order.
    q matches the positions in the old support with their positions in the new one.
    Only the overall sign c and the position map q may vary by support. -/
def Maps (r : Nat) (p : Perm t) (s : Mask) (A B : Matrix) : Prop :=
  ∀ x, Support x r t → ∃ y, Support y r t ∧ ∃ q : Perm r, ∃ c : Bool, ∀ i, i ≤ r →
    y (q.f i) = p.f (x i) ∧ sign B y r (q.f i) = (sign A x r i ^^ s (x i) ^^ c)

def unwind (p : Perm t) (s : Mask) : Mask := fun j => s (p.g j)

/-- Equality of the signed circuit systems after relabeling and reorientation.
    The reverse inclusion uses exactly the inverse signed permutation. -/
def Iso (r t : Nat) (A B : Matrix) : Prop :=
  ∃ p : Perm t, ∃ s : Mask, Maps r p s A B ∧ Maps r p.inv (unwind p s) B A

def off : Mask := fun _ => false

theorem Maps.id (r t : Nat) (A : Matrix) : Maps r (Perm.unit t) off A A := by
  intro x hx
  exact ⟨x,hx,Perm.unit r,false,fun _ _ => ⟨rfl,by simp [Perm.unit,off]⟩⟩

theorem Iso.refl (r t : Nat) (A : Matrix) : Iso r t A A :=
  ⟨Perm.unit t,off,Maps.id _ _ _,Maps.id _ _ _⟩

theorem Iso.symm (e : Iso r t A B) : Iso r t B A := by
  obtain ⟨p,s,h,g⟩ := e
  refine ⟨p.inv,unwind p s,g,?_⟩
  have eq : unwind p.inv (unwind p s) = s := by funext i; exact congrArg s (p.gf i)
  rw [eq]; exact h

theorem Maps.compose {p q : Perm t} {s z : Mask} (h : Maps r p s A B) (k : Maps r q z B C) :
    Maps r (p.thenP q) (fun j => s j ^^ z (p.f j)) A C := by
  intro x hx
  obtain ⟨y,hy,u,a,eu⟩ := h x hx
  obtain ⟨w,hw,v,b,ev⟩ := k y hy
  refine ⟨w,hw,u.thenP v,a ^^ b,?_⟩
  intro i hi
  obtain ⟨e,d⟩ := eu i hi
  obtain ⟨f,g⟩ := ev (u.f i) (u.inside i hi)
  simp only [Perm.thenP,f,g,e,d]
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm,true_and]

theorem Iso.trans (h : Iso r t A B) (k : Iso r t B C) : Iso r t A C := by
  obtain ⟨p,s,h,d⟩ := h
  obtain ⟨q,z,k,e⟩ := k
  refine ⟨p.thenP q,_,h.compose k,?_⟩
  have eq : unwind (p.thenP q) (fun j => s j ^^ z (p.f j)) =
      (fun j => unwind q z j ^^ unwind p s (q.inv.f j)) := by
    funext j; simp [unwind,Perm.thenP,Perm.inv,p.fg,Bool.xor_comm]
  rw [eq]; exact e.compose d

/-- A sufficient test for Maps. Matching a crossing after the sign
    choice that makes the old circuit monochromatic recovers all its signs. -/
theorem from_cross {p : Perm t} {s : Mask}
    (h : ∀ x, Support x r t → ∃ y, Support y r t ∧ ∃ q : Perm r,
      (∀ i, i ≤ r → y (q.f i) = p.f (x i)) ∧
      ∀ f g : Mask, (∀ i, i ≤ r → g (y (q.f i)) = (f (x i) ^^ s (x i))) →
        Crosses (twist A f) x r → Crosses (twist B g) y r) :
    Maps r p s A B := by
  intro x hx
  obtain ⟨y,hy,q,eq,cross⟩ := h x hx
  obtain ⟨f,hf,_⟩ := extend_flags x (sign A x r) r hx.1
  let g : Mask := fun j => f (p.g j) ^^ s (p.g j)
  have eg (i : Nat) (hi : i ≤ r) : g (y (q.f i)) = (f (x i) ^^ s (x i)) := by
    simp only [g,eq i hi,p.gf]
  have old : Crosses (twist A f) x r := by
    apply (cross_iff _ _ _ _).mpr
    exact ⟨false,fun i hi => by rw [hf i hi]; simp⟩
  obtain ⟨c,hc⟩ := (cross_iff _ _ _ _).mp (cross f g eg old)
  refine ⟨y,hy,q,c,fun i hi => ⟨eq i hi,?_⟩⟩
  have z := hc (q.f i) (q.inside i hi)
  rw [eg i hi,hf i hi] at z
  exact (solve_flip _ _ _).mp (by rw [Bool.xor_comm]; exact z) |>.symm

#print axioms Iso.trans
#print axioms from_cross
end SAIL.Lawrence.Finite.Long.Signed
