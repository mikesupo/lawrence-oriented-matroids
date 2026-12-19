/- The abstract axioms are stable under a single signed permutation. -/
import TransportOM
set_option autoImplicit false
namespace SAIL.Lawrence.OM
open Finite.Long.Signed

variable {t : Nat} {C D : Family} {p : Perm t} {s : Mask}

theorem image_bit (p : Perm t) (s : Mask) (v : Vec) (i : Nat) (b : Bool) :
    act p s v (p.f i) = some (b ^^ s i) ↔ v i = some b := by
  rw [at_image]
  cases v i with
  | none => simp
  | some a => cases a <;> cases b <;> cases s i <;> decide

theorem image_zero (p : Perm t) (s : Mask) (v : Vec) (i : Nat) :
    act p s v (p.f i) = none ↔ v i = none := by
  rw [at_image]; cases v i <;> simp

theorem act_neg (p : Perm t) (s : Mask) (v : Vec) :
    act p s (neg v) = neg (act p s v) := by
  funext j
  simp only [neg,act,switch]
  cases v (p.g j) with
  | none => rfl
  | some b => cases b <;> cases s (p.g j) <;> rfl

theorem act_inj (p : Perm t) (s : Mask) {v w : Vec} (e : act p s v = act p s w) : v = w := by
  rw [← undo p s v,e,undo]

theorem act_sub (p : Perm t) (s : Mask) {v w : Vec} (h : Sub v w) :
    Sub (act p s v) (act p s w) := by
  rintro j ⟨b,u⟩
  have pr : Present v (p.g j) := by
    simp only [act,switch] at u
    cases e : v (p.g j) with
    | none => rw [e] at u; contradiction
    | some a => exact ⟨a,e⟩
  obtain ⟨c,g⟩ := h _ pr
  exact ⟨c ^^ s (p.g j),by simp [act,switch,g]⟩

theorem Moves.laws (h : Moves p s C D) (d : Axioms t D) : Axioms t C where
  ground := by
    intro v hv j high
    apply (image_zero p s v j).mp
    apply d.ground _ ((h v).mp hv)
    apply Nat.lt_of_not_ge
    intro u
    have low := p.back _ u
    rw [p.gf] at low; omega
  C0 := by
    intro f
    have eq : act p s (fun _ => none) = (fun _ => none) := by rfl
    exact d.C0 (eq ▸ (h _).mp f)
  C1 := by
    intro v hv
    rw [h,act_neg]
    exact d.C1 _ ((h v).mp hv)
  C2 := by
    intro v w hv hw inc
    rcases d.C2 _ _ ((h v).mp hv) ((h w).mp hw) (act_sub p s inc) with a|a
    · exact Or.inl (act_inj p s a)
    · rw [← act_neg] at a
      exact Or.inr (act_inj p s a)
  C3 := by
    intro v w hv hw ne e b pos opp
    have diff : act p s v ≠ neg (act p s w) := by
      rw [← act_neg]; exact fun u => ne (act_inj p s u)
    have u := (image_bit p s v e b).mpr pos
    have a := (image_bit p s w e (!b)).mpr opp
    rw [show ((!b) ^^ s e) = !(b ^^ s e) by cases b <;> cases s e <;> rfl] at a
    obtain ⟨z,q,zero,allow⟩ := d.C3 _ _ ((h v).mp hv) ((h w).mp hw) diff _ _ u a
    let y := act p.inv (unwind p s) z
    have yy : act p s y = z := redo _ _ _
    refine ⟨y,(h.back _).mp q,(image_zero p s y e).mp (by rw [yy];exact zero),?_⟩
    intro j c hj
    have bit := (image_bit p s y j c).mpr hj
    rw [yy] at bit
    exact (allow _ _ bit).imp (image_bit p s v j c).mp (image_bit p s w j c).mp

theorem reoriented_axioms (d : Axioms t C) (s : Mask) : Axioms t (reorient s C) :=
  Moves.laws (p:=Perm.unit t) (s:=s) (fun _ => Iff.rfl) d

#print axioms Moves.laws
#print axioms reoriented_axioms
end SAIL.Lawrence.OM
