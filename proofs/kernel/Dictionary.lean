/- No hidden order requirement in the earlier notion of isomorphism.
   Abstract vector transport is equivalent to the earlier support maps. -/
import ActionsOM
import Labels
set_option autoImplicit false
namespace SAIL.Lawrence.OM
open Finite.Long.Signed

variable {r t : Nat} {A B : Matrix} {p : Perm t} {s : Mask}

theorem map_vector (h : Maps r p s A B) {v : Vec} (hv : circuits A r t v) :
    circuits B r t (act p s v) := by
  obtain ⟨x,hx,b,g⟩ := hv
  obtain ⟨y,hy,q,c,m⟩ := h x hx
  have point (i : Nat) (hi : i ≤ r) :
      act p s v (y (q.f i)) = some (sign B y r (q.f i) ^^ (b ^^ c)) := by
    obtain ⟨l,e⟩ := m i hi
    have a := g.atPos hi
    simp only [word] at a
    rw [l,e,at_image,a]
    simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  refine ⟨y,hy,b ^^ c,fun j a => ?_⟩
  constructor
  · intro u
    have pr : Present v (p.g j) := by
      simp only [act,switch] at u
      cases z : v (p.g j) with
      | none => rw [z] at u; contradiction
      | some b => exact ⟨_,z⟩
    obtain ⟨d,hd⟩ := pr
    obtain ⟨i,hi,ei,_⟩ := (g _ _).mp hd
    change x i = p.g j at ei
    have label : y (q.f i) = j := by rw [(m i hi).1,ei,p.fg]
    have eq := point i hi
    rw [label,u] at eq
    exact ⟨_,q.inside _ hi,label,(Option.some.inj eq).symm⟩
  · rintro ⟨i,hi,li,ei⟩
    have eq := point (q.g i) (q.back i hi)
    rw [q.fg] at eq
    simp only [word] at li ei
    rwa [li,ei] at eq

/-- Given an image for each position and a preimage for every target,
    construct the position permutation, extending it by the identity. -/
theorem match_positions {x y : Labels} (hx : Support x r t) (hy : Support y r t)
    (P : Nat → Nat → Prop)
    (forward : ∀ i, i ≤ r → ∃ j, j ≤ r ∧ y j = p.f (x i) ∧ P i j)
    (back : ∀ j, j ≤ r → ∃ i, i ≤ r ∧ y j = p.f (x i)) :
    ∃ q : Perm r, ∀ i, i ≤ r → y (q.f i) = p.f (x i) ∧ P i (q.f i) := by
  classical
  let f := fun i => if h : i ≤ r then (forward i h).choose else 0
  let g := fun j => if h : j ≤ r then (back j h).choose else 0
  have F (i : Nat) (hi : i ≤ r) : f i ≤ r ∧ y (f i) = p.f (x i) ∧ P i (f i) := by
    simpa only [f,dif_pos hi] using (forward i hi).choose_spec
  have G (j : Nat) (hj : j ≤ r) : g j ≤ r ∧ y j = p.f (x (g j)) := by
    simpa only [g,dif_pos hj] using (back j hj).choose_spec
  have gf (i : Nat) (hi : i ≤ r) : g (f i) = i := by
    obtain ⟨a,b,_⟩ := F i hi
    obtain ⟨u,e⟩ := G _ a
    have z := congrArg p.g (e.symm.trans b)
    rw [p.gf,p.gf] at z
    exact (word_path (fun _ _ => false) hx false).inj u hi z
  have fg (j : Nat) (hj : j ≤ r) : f (g j) = j := by
    obtain ⟨a,b⟩ := G j hj
    obtain ⟨u,e,_⟩ := F _ a
    exact (word_path (fun _ _ => false) hy false).inj u hj (e.trans b.symm)
  obtain ⟨q,m,_⟩ := lift_bijection r f g (fun i hi => (F i hi).1) (fun j hj => (G j hj).1) gf fg
  exact ⟨q,fun i hi => by rw [(m i hi).1]; exact (F i hi).2⟩

theorem vector_map (h : ∀ v, circuits A r t v → circuits B r t (act p s v)) : Maps r p s A B := by
  intro x hx
  obtain ⟨v,hv,g⟩ := support_realized A hx false
  obtain ⟨y,hy,c,f⟩ := h v hv
  let P := fun i j => sign B y r j = (sign A x r i ^^ s (x i) ^^ c)
  have forward (i : Nat) (hi : i ≤ r) : ∃ j, j ≤ r ∧ y j = p.f (x i) ∧ P i j := by
    have a := g.atPos hi
    simp [word] at a
    obtain ⟨j,hj,l,e⟩ := (f _ _).mp ((image_bit p s v (x i) _).mpr a)
    simp only [word] at e
    exact ⟨j,hj,l,by unfold P; rw [← e];simp⟩
  have back (j : Nat) (hj : j ≤ r) : ∃ i, i ≤ r ∧ y j = p.f (x i) := by
    have a := f.atPos hj
    simp only [word,act,switch] at a
    cases e : v (p.g (y j)) with
    | none => rw [e] at a; contradiction
    | some b =>
      obtain ⟨i,hi,label,_⟩ := (g _ _).mp e
      change x i = p.g (y j) at label
      exact ⟨i,hi,by rw [label,p.fg]⟩
  obtain ⟨q,u⟩ := match_positions (p:=p) hx hy P forward back
  exact ⟨y,hy,q,c,u⟩

theorem moves_iff : Moves p s (circuits A r t) (circuits B r t) ↔
    Maps r p s A B ∧ Maps r p.inv (unwind p s) B A := by
  constructor
  · intro h
    exact ⟨vector_map (fun v => (h v).mp),vector_map (fun w => (h.back w).mp)⟩
  · rintro ⟨a,b⟩ v
    refine ⟨map_vector a,?_⟩
    intro u
    have z := map_vector b u
    rwa [undo] at z

theorem equivalent_iff : Equivalent t (lawrence A r t).circuits (lawrence B r t).circuits ↔
    Iso r t A B :=
  exists_congr fun _ => exists_congr fun _ => moves_iff

theorem fixed_iff : (∃ s, Moves (Perm.unit t) s (circuits A r t) (circuits B r t)) ↔
    SameBoard A B r t := by
  rw [board_iff]
  exact exists_congr fun _ => moves_iff

#print axioms moves_iff
#print axioms equivalent_iff
#print axioms fixed_iff
end SAIL.Lawrence.OM
