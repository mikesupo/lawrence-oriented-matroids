/- Signed permutations of abstract sign vectors. -/
import OMScore
import Preserve
set_option autoImplicit false
namespace SAIL.Lawrence.OM
open Finite.Long.Signed

variable {r t k : Nat} {C D E : Family} {p q : Perm t} {s z : Mask}

/-- First flip the signs in s, then move coordinate i to p(i). -/
def act (p : Perm t) (s : Mask) (v : Vec) : Vec := fun j => switch s v (p.g j)
def Moves (p : Perm t) (s : Mask) (C D : Family) := ∀ v, C v ↔ D (act p s v)
def Equivalent (t : Nat) (C D : Family) := ∃ p : Perm t, ∃ s, Moves p s C D

theorem at_image (p : Perm t) (s : Mask) (v : Vec) (i : Nat) :
    act p s v (p.f i) = (v i).map (fun b => b ^^ s i) := by
  simp [act,switch,p.gf]

theorem undo (p : Perm t) (s : Mask) (v : Vec) :
    act p.inv (unwind p s) (act p s v) = v := by
  funext j
  simp only [act,Perm.inv,switch,unwind,p.gf]
  cases v j <;> simp

theorem redo (p : Perm t) (s : Mask) (v : Vec) :
    act p s (act p.inv (unwind p s) v) = v := by
  funext j
  simp only [act,Perm.inv,switch,unwind,p.fg]
  cases v j <;> simp

theorem Moves.back (h : Moves p s C D) : Moves p.inv (unwind p s) D C := by
  intro v; rw [h,redo]

theorem Equivalent.refl (C : Family) (t : Nat) : Equivalent t C C := by
  refine ⟨Perm.unit t,off,fun v => ?_⟩
  have a : act (Perm.unit t) off v = v := by
    funext j; simp [act,switch,Perm.unit,off]
  rw [a]

theorem Equivalent.symm (h : Equivalent t C D) : Equivalent t D C := by
  obtain ⟨p,s,m⟩ := h; exact ⟨_,_,m.back⟩

theorem Equivalent.trans (h : Equivalent t C D) (g : Equivalent t D E) : Equivalent t C E := by
  obtain ⟨p,s,m⟩ := h
  obtain ⟨q,z,n⟩ := g
  refine ⟨p.thenP q,fun j => s j ^^ z (p.f j),fun v => ?_⟩
  rw [m,n]
  have eq : act q z (act p s v) = act (p.thenP q) (fun j => s j ^^ z (p.f j)) v := by
    funext j
    simp only [act,switch,Perm.thenP,p.fg]
    cases v (p.g (q.g j)) <;> simp [Bool.xor_assoc]
  rw [eq]

theorem perm_weight (p : Perm t) (f : Mask) :
    weight (fun j => f (p.g j)) (t+1) = weight f (t+1) := by
  apply Nat.le_antisymm (perm_cost p f)
  simpa [Perm.inv,p.gf] using perm_cost p.inv (fun j => f (p.g j))

theorem Moves.independent (h : Moves p s C D) (S : Mask) :
    Independent C S ↔ Independent D (fun j => S (p.g j)) := by
  unfold Independent
  apply not_congr
  constructor
  · rintro ⟨v,u,g⟩
    refine ⟨_,(h v).mp u,?_⟩
    rintro j ⟨b,f⟩
    apply g
    simp only [act,switch] at f
    cases c : v (p.g j) with
    | none => rw [c] at f; contradiction
    | some a => exact ⟨a,c⟩
  · rintro ⟨w,u,g⟩
    refine ⟨_,(h.back w).mp u,?_⟩
    rintro j ⟨b,f⟩
    have pr : Present w (p.f j) := by
      simp only [act,Perm.inv,switch] at f
      cases c : w (p.f j) with
      | none => rw [c] at f; contradiction
      | some a => exact ⟨a,c⟩
    simpa only [p.gf] using g _ pr

theorem Equivalent.uniform (h : Equivalent t C D) (u : UniformRank D r t) :
    UniformRank C r t := by
  obtain ⟨p,s,m⟩ := h
  refine ⟨u.1,fun S => ?_⟩
  rw [m.independent S,u.2,perm_weight]

/-- Transport a qualifying mask to the other labeling. -/
theorem Moves.qualifies (h : Moves p s C D) (f : Mask) (ok : Balanced (reorient f C) t k) :
    Balanced (reorient (push p s f) D) t k := by
  intro w hw a
  let u := switch (push p s f) w
  have good := (h.back u).mp hw
  let v := switch f (act p.inv (unwind p s) u)
  have hv : reorient f C v := by
    unfold reorient v; rw [switch_twice]; exact good
  have e (i : Nat) (hi : i ≤ t) : v i = w (p.f i) := by
    simp only [v,u,switch,act,Perm.inv,unwind,p.gf,push_apply p s f i hi]
    cases w (p.f i) with
    | none => rfl
    | some b => cases b <;> cases f i <;> cases s i <;> rfl
  have eq : weight (flags v a) (t+1) = weight (fun i => flags w a (p.f i)) (t+1) := by
    apply weight_congr
    intro i hi
    unfold flags
    rw [e i (by omega)]
  have bound := ok v hv a
  rw [eq] at bound
  exact Nat.lt_of_lt_of_le bound (perm_cost p.inv (flags w a))

noncomputable def qualifies (C : Family) (t k : Nat) (f : Mask) : Bool := by
  classical
  exact decide (Balanced (reorient f C) t k)

theorem qual_iff (C : Family) (t k : Nat) (f : Mask) :
    qualifies C t k f = true ↔ Balanced (reorient f C) t k := by
  classical
  simp [qualifies]

theorem scores (C : Family) (t k : Nat) :
    score C t k = cube (t+1) (fun f => (qualifies C t k f).toNat) := by
  classical
  unfold score
  apply congrArg (cube (t+1)); funext f
  by_cases a : Balanced (reorient f C) t k <;> simp [qualifies,a]

theorem Moves.le (h : Moves p s C D) (k : Nat) : score C t k ≤ score D t k := by
  rw [scores,scores]
  apply cube_inject p s
  intro f a
  exact (qual_iff _ _ _ _).mpr (h.qualifies f ((qual_iff _ _ _ _).mp a))

theorem Equivalent.score_eq (h : Equivalent t C D) (k : Nat) : score C t k = score D t k := by
  obtain ⟨p,s,m⟩ := h
  exact Nat.le_antisymm (m.le k) (m.back.le k)

#print axioms Equivalent.trans
#print axioms Equivalent.uniform
#print axioms Equivalent.score_eq
end SAIL.Lawrence.OM
