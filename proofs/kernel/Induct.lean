/- The unbounded induction. All size variables here count gaps. -/
import Reflect
import Double
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

structure Peak (r t : Nat) : Prop where
  upper : ∀ A, F r t A ≤ M r t
  maxOnly : ∀ A, F r t A = M r t → Flat r t A
  drop : ∀ A, ¬ Flat r t A → F r t A + delta r ≤ M r t
  nextOnly : ∀ A, F r t A + delta r = M r t → Single r t A

theorem entry {r t : Nat} (a : 6 ≤ r) (b : r ≤ 8) (base : t = start r) :
    Peak r t := by
  have u : r+2 ≤ t := by unfold start at base; omega
  have scope : inScope r (t+1) := by unfold inScope; unfold start at base; omega
  have h : Extremal r (t+1) (M r t) (M r t - delta r) := by
    have e : scoreOf r (t+1) positive = M r t :=
      flat_score a b (Nat.le_of_eq base.symm) (positive_flat r t)
    rw [← e]
    exact Kernel.small_extrema _ _ scope b
  have maxOnly (A : Matrix) (e : F r t A = M r t) : Flat r t A :=
    (flat_iff _ _ _).mpr ((h.firstIff A).mp e)
  refine ⟨h.upper,maxOnly,?_,?_⟩
  · intro A bad
    have f : scoreOf r (t+1) A = F r t A := rfl
    have l := h.upper A
    rw [f] at l
    have lt : F r t A < M r t := Nat.lt_of_le_of_ne l (fun e => bad (maxOnly A e))
    have v := h.noIntermediate A lt
    rw [f] at v
    have w := h.gap
    omega
  · intro A e
    apply (single_iff a u _).mpr
    apply (h.secondIff A).mp
    change F r t A = _
    omega

structure Lower (r t : Nat) : Prop where
  upper : ∀ A, F (r-1) t A ≤ M (r-1) t
  exactTop : 7 ≤ r → ∀ A, F (r-1) t A = M (r-1) t → Flat (r-1) t A

theorem drop_end {r t : Nat} (a : 6 ≤ r) (b : r ≤ 8) (u : start r ≤ t)
    (same : Peak r t) (low : Lower r t) (A : Matrix) (bad : ¬ Flat r t A) :
    F r (t+1) A + delta r ≤ M r (t+1) := by
  have x := endpoint r t A
  have y := same.drop A bad
  have z := low.upper A
  rw [pascal a b u]
  omega

structure Forced (r t : Nat) (A : Matrix) : Prop where
  listed : ¬ Flat r t A → Single r t A
  shrink : ¬ Flat r t A → 7 ≤ r → Flat (r-1) t A

theorem forced {r t : Nat} (a : 6 ≤ r) (b : r ≤ 8) (u : start r ≤ t)
    (same : Peak r t) (low : Lower r t) (A : Matrix)
    (eq : F r (t+1) A + delta r = M r (t+1)) : Forced r t A := by
  rw [pascal a b u] at eq
  have x := endpoint r t A
  have z := low.upper A
  constructor
  · intro bad
    apply same.nextOnly A
    have := same.drop A bad; omega
  · intro bad k
    apply low.exactTop k A
    have := same.drop A bad; omega

theorem child_location {r t : Nat} {A : Matrix}
    (h : Forced r t A) (i j : Nat) (p : Pair r t i j) (d : D A i j) :
    N r i j ∨ R r t i j := by
  rcases h.listed (fun f => f i j p d) with s|s
  · exact .inl ((s _ _ p).mp d)
  · exact .inr ((s _ _ p).mp d)

theorem forced_shape {r t : Nat} (a : 6 ≤ r) (big : r+2 ≤ t) (past : 9 ≤ t) (A : Matrix)
    (h : Forced r t A) (g : Forced r t (turn r (t+1) A)) (nf : ¬ Flat r (t+1) A) :
    Single r (t+1) A ∨ (r = 6 ∧ double (t+1) A) := by
  have loc (i j : Nat) (p : Pair r (t+1) i j) (d : D A i j) :
      N r i j ∨ R r (t+1) i j := by
    have x : Pair r t i j → N r i j ∨ R r t i j := fun u => child_location h i j u d
    have y : Pair r t (r-3-i) (t-j) → N r (r-3-i) (t-j) ∨ R r t (r-3-i) (t-j) :=
      fun u => child_location g _ _ u (to_turn p d)
    have sx : Pair r t i j → 7 ≤ r → i = r-3 := by
      intro m k
      have flat := h.shrink (fun f => f i j m d) k
      apply Classical.byContradiction; intro no
      apply flat i j _ d
      unfold Pair at *; omega
    have sy : Pair r t (r-3-i) (t-j) → 7 ≤ r → r-3-i = r-3 := by
      intro m k
      have de := to_turn p d
      have flat := g.shrink (fun f => f _ _ m de) k
      apply Classical.byContradiction; intro no
      apply flat (r-3-i) (t-j) _ de
      unfold Pair at *; omega
    by_cases e : r = 6
    · subst r; simp only [N,R,if_true,Pair] at x y p ⊢; omega
    · simp only [N,R,if_neg e,Pair] at x y p sx sy ⊢
      omega
  have one (i j k l : Nat) (p : Pair r (t+1) i j) (q : Pair r (t+1) k l)
      (d : D A i j) (e : D A k l) (n : N r i j) (f : R r (t+1) k l) : r = 6 := by
    by_cases c : r = 6
    · exact c
    · simp only [N,R,if_neg c] at n f
      have px : Pair r t i j := by unfold Pair; omega
      have h' := h.shrink (fun u => u _ _ px d) (by omega)
      exact False.elim (h' k l (by unfold Pair; omega) e)
  have uniqN (i j k l : Nat) (n : N r i j) (m : N r k l) : i=k ∧ j=l := by
    by_cases e : r = 6 <;> simp [N,e] at n m <;> omega
  have uniqR (i j k l : Nat) (n : R r (t+1) i j) (m : R r (t+1) k l) : i=k ∧ j=l := by
    by_cases e : r = 6 <;> simp [R,e] at n m <;> omega
  by_cases nn : ∃ i j, Pair r (t+1) i j ∧ D A i j ∧ N r i j
  · obtain ⟨i,j,p,d,n⟩ := nn
    have near (v w : Nat) (z : N r v w) : D A v w := by
      obtain ⟨rfl,rfl⟩ := uniqN _ _ _ _ n z; exact d
    by_cases rr : ∃ k l, Pair r (t+1) k l ∧ D A k l ∧ R r (t+1) k l
    · obtain ⟨k,l,q,e,f⟩ := rr
      have eq := one _ _ _ _ p q d e n f
      subst r
      refine .inr ⟨rfl,fun v w g => ⟨loc v w g,?_⟩⟩
      rintro (y|y)
      · exact near v w y
      · obtain ⟨rfl,rfl⟩ := uniqR _ _ _ _ f y; exact e
    · refine .inl (.inl (fun v w g => ⟨fun y => ?_,near v w⟩))
      exact (loc v w g y).resolve_right (fun f => rr ⟨v,w,g,y,f⟩)
  · have far (i j : Nat) (p : Pair r (t+1) i j) (d : D A i j) : R r (t+1) i j :=
      (loc i j p d).resolve_left (fun n => nn ⟨i,j,p,d,n⟩)
    obtain ⟨k,l,q,e⟩ := not_flat nf
    refine .inl (.inr (fun i j p => ⟨far i j p,fun y => ?_⟩))
    obtain ⟨rfl,rfl⟩ := uniqR _ _ _ _ (far k l q e) y; exact e

theorem lift_peak {r t : Nat} (a : 6 ≤ r) (b : r ≤ 8) (u : start r ≤ t)
    (same : Peak r t) (low : Lower r t) : Peak r (t+1) := by
  have big : r+2 ≤ t := by unfold start at u; omega
  have pos := (usable a b).2.2.2.2.2.1
  have upper (A : Matrix) : F r (t+1) A ≤ M r (t+1) := by
    have := endpoint r t A
    rw [pascal a b u]
    exact Nat.le_trans this (Nat.add_le_add (same.upper A) (low.upper A))
  have drop (A : Matrix) (nf : ¬ Flat r (t+1) A) : F r (t+1) A + delta r ≤ M r (t+1) := by
    rcases split_defect big nf with h|h
    · exact drop_end a b u same low A h
    · rw [← F_turn r (t+1) A]
      exact drop_end a b u same low _ h
  refine ⟨upper,?_,drop,?_⟩
  · intro A eq
    apply Classical.byContradiction
    intro bad
    have := drop A bad; omega
  · intro A eq
    have nf : ¬ Flat r (t+1) A := by
      intro f; have := flat_score a b (show start r ≤ t+1 by omega) f; omega
    have h := forced a b u same low A eq
    have g := forced a b u same low (turn r (t+1) A) (by rw [F_turn]; exact eq)
    by_cases k : 9 ≤ t
    · rcases forced_shape a big k A h g nf with s|⟨e,d⟩
      · exact s
      · subst r
        have := double_bound (by omega) A d
        rw [show delta 6 = 4 by rfl] at eq; omega
    · have s : r = 6 ∧ t = 8 := by unfold start at u; omega
      obtain ⟨rfl,rfl⟩ := s
      have g' := Kernel.small_extrema 6 10 (by unfold inScope; omega) (by decide)
      apply (single_iff a (by omega) _).mpr
      apply (g'.secondIff A).mp
      change F 6 (8+1) A = F 6 (8+1) positive - delta 6
      rw [flat_score a b (show start 6 ≤ 8+1 by decide) (positive_flat _ _)]
      rw [← eq,Nat.add_sub_cancel]

theorem all_peak (t r : Nat) (a : 6 ≤ r) (b : r ≤ 8) (u : start r ≤ t) : Peak r t := by
  induction t generalizing r with
  | zero => unfold start at u; omega
  | succ t ih =>
    by_cases e : t+1 = start r
    · exact entry a b e
    have v : start r ≤ t := by omega
    apply lift_peak a b v (ih r a b v)
    by_cases k : r = 6
    · subst r
      refine ⟨fun A => ?_,by omega⟩
      change F 5 t A ≤ M 5 t
      rw [fifth]; exact five_upper t (by unfold start at v; omega) A
    · have s := ih (r-1) (by omega) (by omega) (by unfold start at *; omega)
      exact ⟨s.upper,fun _ => s.maxOnly⟩

#print axioms all_peak
end SAIL.Lawrence.Finite.Long
