/- Vertical disagreements are the local witnesses for failure of column constancy. -/
import Reverse
import Ladder
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

def Cell (r t i j : Nat) : Prop := i+1 < r ∧ i < j ∧ r+j ≤ i+t
def Pair (r t i j : Nat) : Prop := i+2 < r ∧ i+1 < j ∧ r+j ≤ i+t
def D (A : Matrix) (i j : Nat) : Prop := board A i j ≠ board A (i+1) j
def Flat (r t : Nat) (A : Matrix) : Prop := ∀ i j, Pair r t i j → ¬ D A i j
def Shape (r t : Nat) (A : Matrix) (P : Nat → Nat → Prop) : Prop :=
  ∀ i j, Pair r t i j → (D A i j ↔ P i j)
def N (r : Nat) (i j : Nat) : Prop :=
  if r = 6 then i = 1 ∧ j = 3 else i = r-3 ∧ j = r-1
def R (r t : Nat) (i j : Nat) : Prop :=
  if r = 6 then i = 2 ∧ j = t-4 else i = 0 ∧ j = t-r
def Single (r t : Nat) (A : Matrix) := Shape r t A (N r) ∨ Shape r t A (R r t)
def cfg (r t : Nat) := mk r (t+1)

theorem cfg_t (r t : Nat) : (cfg r t).t = t := rfl
theorem cfg_r (r t : Nat) : (cfg r t).r = r := rfl

theorem cell_iff (r t i j : Nat) :
    Cell r t i j ↔ lo (cfg r t) j ≤ i ∧ i < hi (cfg r t) j := by
  simp only [Cell,lo,hi,cfg_t,cfg_r]; omega

theorem adjacent_flat (r t j : Nat) (B : Gap) :
    constant (cfg r t) j B = true ↔ ∀ i, Pair r t i j → B i = B (i+1) := by
  rw [constant_iff]
  simp only [lo,hi,cfg_t,cfg_r,Pair]
  constructor
  · intro h i p
    exact (h i (by omega) (by omega)).trans (h (i+1) (by omega) (by omega)).symm
  · intro h i a b
    induction i with
    | zero => congr 1; omega
    | succ i ih =>
      by_cases s : i+1 = r+j-t
      · rw [s]
      rw [← h i (by omega)]
      apply ih <;> omega

theorem flat_iff (r t : Nat) (A : Matrix) : Flat r t A ↔ UniformBoard (cfg r t) A := by
  constructor
  · intro h j _
    exact (adjacent_flat _ _ _ _).mpr (fun i p => Classical.byContradiction (h i j p))
  · intro h i j p d
    exact d ((adjacent_flat _ _ _ _).mp (h j (by rw [cfg_t]; unfold Pair at p; omega)) i p)

theorem not_flat {r t : Nat} {A : Matrix} (h : ¬ Flat r t A) :
    ∃ i j, Pair r t i j ∧ D A i j := by
  unfold Flat at h
  apply Classical.byContradiction
  intro no
  exact h (fun i j hp d => no ⟨i,j,hp,d⟩)

def Fixes (r t : Nat) (A : Matrix) (p : Nat × Nat) :=
  ∀ j, j < t → constant (cfg r t) j
    (fun i => board A i j ^^ decide (j = p.2 ∧ i = p.1)) = true

def Edge (p : Nat × Nat) (i j : Nat) := j = p.2 ∧ (i = p.1 ∨ i+1 = p.1)

theorem correct_pair (x y : Bool) (i j : Nat) (p : Nat × Nat) :
    ((x ^^ decide (j = p.2 ∧ i = p.1)) = (y ^^ decide (j = p.2 ∧ i+1 = p.1))) ↔
    ((x ≠ y) ↔ Edge p i j) := by
  unfold Edge
  by_cases a : j = p.2
  · by_cases b : i = p.1
    · have c : i+1 ≠ p.1 := by omega
      cases x <;> cases y <;> simp [a,b,c]
    · by_cases c : i+1 = p.1 <;> cases x <;> cases y <;> simp [a,b,c]
  · simp [a]

theorem fixes_iff (r t : Nat) (A : Matrix) (p : Nat × Nat) :
    Fixes r t A p ↔ Shape r t A (Edge p) := by
  simp only [Fixes,adjacent_flat,correct_pair,Shape,D]
  constructor
  · exact fun h i j hp => h j (by unfold Pair at hp; omega) i hp
  · exact fun h j _ i hp => h i j hp

theorem beqEq (x y : Nat) : (x == y) = decide (x=y) := by
  apply Bool.eq_iff_iff.mpr; simp

theorem listed (r t : Nat) (A : Matrix) :
    SingleChange (cfg r t) A ↔
    ¬ Flat r t A ∧ ∃ p, (p = left (cfg r t) ∨ p = right (cfg r t)) ∧
      Cell r t p.1 p.2 ∧ Fixes r t A p := by
  let c := cfg r t
  constructor
  · rintro ⟨j,hj,⟨bad,h⟩,rest⟩
    have nf : ¬ Flat r t A := fun u => bad ((flat_iff _ _ _).mp u j hj)
    have use (p : Nat × Nat) (hp : p = left c ∨ p = right c)
        (ok : exceptAt c j (fun i => board A i j) p = true) :
        ∃ p, (p = left c ∨ p = right c) ∧ Cell r t p.1 p.2 ∧ Fixes r t A p := by
      simp only [exceptAt, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      obtain ⟨⟨eq,g⟩,q⟩ := ok
      refine ⟨p,hp,by rw [eq]; exact (cell_iff _ _ _ _).mpr g,?_⟩
      intro k hk
      by_cases e : k = j
      · subst k; simpa [eq,c,beqEq] using q
      · simp only [eq,e,false_and,decide_false,Bool.xor_false]
        exact rest k hk e
    exact ⟨nf,h.elim (use _ (.inl rfl)) (use _ (.inr rfl))⟩
  · rintro ⟨nf,p,hp,hcell,f⟩
    have hj : p.2 < t := by unfold Cell at hcell; omega
    have rest (j : Nat) (hj' : j < t) (e : j ≠ p.2) : uniformAt c A j := by
      have g := f j hj'
      simp only [e,false_and,decide_false,Bool.xor_false] at g
      exact g
    have bad : ¬ uniformAt c A p.2 := by
      intro h; apply nf; apply (flat_iff _ _ _).mpr
      intro j b
      by_cases e : j = p.2
      · rw [e]; exact h
      · exact rest j b e
    have ok : exceptAt c p.2 (fun i => board A i p.2) p = true := by
      simp only [exceptAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
      exact ⟨⟨trivial,(cell_iff _ _ _ _).mp hcell⟩,by simpa [beqEq,c] using f p.2 hj⟩
    refine ⟨p.2,hj,⟨bad,?_⟩,rest⟩
    rcases hp with e|e
    · left; subst p; exact ok
    · right; subst p; exact ok

theorem positions {r t : Nat} (a : 6 ≤ r) (b : r+2 ≤ t) :
    (∃ i j, Pair r t i j ∧ N r i j) ∧ (∃ i j, Pair r t i j ∧ R r t i j) := by
  by_cases e : r = 6
  · refine ⟨⟨1,3,?_⟩,⟨2,t-4,?_⟩⟩ <;> simp [N,R,e,Pair] <;> omega
  · refine ⟨⟨r-3,r-1,?_⟩,⟨0,t-r,?_⟩⟩ <;> simp [N,R,e,Pair] <;> omega

theorem single_bad {r t : Nat} {A : Matrix} (a : 6 ≤ r) (b : r+2 ≤ t)
    (s : Single r t A) : ¬ Flat r t A := by
  obtain ⟨⟨i,j,ij,h⟩,⟨k,l,kl,g⟩⟩ := positions a b
  intro f
  rcases s with s|s
  · exact f i j ij ((s i j ij).mpr h)
  · exact f k l kl ((s k l kl).mpr g)

theorem single_iff {r t : Nat} (a : 6 ≤ r) (b : r+2 ≤ t) (A : Matrix) :
    Single r t A ↔ SingleChange (cfg r t) A := by
  rw [listed]
  have ll : Cell r t (left (cfg r t)).1 (left (cfg r t)).2 ∧
      (Shape r t A (Edge (left (cfg r t))) ↔ Shape r t A (if r = 6 then N r else R r t)) := by
    constructor
    · simp only [Cell,left,cfg_r,cfg_t]; split <;> simp <;> omega
    · have eq (i j : Nat) (p : Pair r t i j) :
          Edge (left (cfg r t)) i j ↔ (if r = 6 then N r else R r t) i j := by
        unfold Pair at p
        by_cases e : r = 6 <;> simp [Edge,left,cfg_r,cfg_t,e,N,R] <;> omega
      unfold Shape; exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun p => iff_congr Iff.rfl (eq i j p)
  have rr : Cell r t (right (cfg r t)).1 (right (cfg r t)).2 ∧
      (Shape r t A (Edge (right (cfg r t))) ↔ Shape r t A (if r = 6 then R r t else N r)) := by
    constructor
    · simp only [Cell,right,cfg_r,cfg_t]; split <;> simp <;> omega
    · have eq (i j : Nat) (p : Pair r t i j) :
          Edge (right (cfg r t)) i j ↔ (if r = 6 then R r t else N r) i j := by
        unfold Pair at p
        by_cases e : r = 6 <;> simp [Edge,right,cfg_r,cfg_t,e,N,R] <;> omega
      unfold Shape; exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun p => iff_congr Iff.rfl (eq i j p)
  have step : Single r t A ↔ Shape r t A (Edge (left (cfg r t))) ∨ Shape r t A (Edge (right (cfg r t))) := by
    rw [ll.2,rr.2]; unfold Single; split
    · exact Iff.rfl
    · exact or_comm
  constructor
  · intro h
    refine ⟨single_bad a b h,?_⟩
    rcases step.mp h with s|s
    · exact ⟨_,.inl rfl,ll.1,(fixes_iff _ _ _ _).mpr s⟩
    · exact ⟨_,.inr rfl,rr.1,(fixes_iff _ _ _ _).mpr s⟩
  · rintro ⟨_,p,hp,_,ok⟩
    apply step.mpr
    rw [fixes_iff] at ok
    rcases hp with rfl|rfl
    · exact .inl ok
    · exact .inr ok
end SAIL.Lawrence.Finite.Long
