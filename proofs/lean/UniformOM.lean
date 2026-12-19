/- Independence and rank from the circuit family alone. -/
import LawrenceOM
set_option autoImplicit false
namespace SAIL.Lawrence.OM

variable {A : Matrix} {r t : Nat} {l : Labels}

def Independent (C : Family) (S : Mask) :=
  ¬ ∃ v, C v ∧ ∀ j, Present v j → S j = true

def UniformRank (C : Family) (r t : Nat) :=
  r ≤ t+1 ∧ ∀ S, Independent C S ↔ weight S (t+1) ≤ r

def Rank (C : Family) (r t : Nat) :=
  (∀ S, Independent C S → weight S (t+1) ≤ r) ∧
    ∃ S, Independent C S ∧ weight S (t+1) = r

theorem unit_weight (n : Nat) : weight (fun _ => true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [weight,ih]

theorem pick_labels (S : Mask) (n : Nat) (enough : r < weight S n) :
    ∃ x : Labels, (∀ i, i < r → x i < x (i+1)) ∧ x r < n ∧ ∀ i, i ≤ r → S (x i) = true := by
  induction n generalizing r with
  | zero => simp [weight] at enough
  | succ n ih =>
    by_cases h : r < weight S n
    · obtain ⟨x,a,b,c⟩ := ih h
      exact ⟨x,a,by omega,c⟩
    rw [weight] at enough
    have w : S n = true := by cases a : S n <;> simp [a] at enough ⊢ <;> omega
    simp only [w,Bool.toNat_true] at enough
    cases r with
    | zero => exact ⟨fun _ => n,by intro i hi; omega,by simp,fun _ _ => w⟩
    | succ r =>
      obtain ⟨x,a,b,c⟩ := ih (r:=r) (by omega)
      let y : Labels := fun i => if i ≤ r then x i else n
      refine ⟨y,?_,by simp [y,show ¬ r+1 ≤ r by omega],?_⟩
      · intro i hi
        by_cases e : i = r
        · subst i; simpa [y,show ¬ r+1 ≤ r by omega] using b
        · simpa only [y,if_pos (show i ≤ r by omega),if_pos (show i+1 ≤ r by omega)] using a i (by omega)
      · intro i hi
        unfold y
        split
        · exact c i (by omega)
        · exact w

theorem support_realized (A : Matrix) (h : Support l r t) (b : Bool) :
    ∃ v, circuits A r t v ∧ Graph r (word A r l b) v := by
  obtain ⟨v,g⟩ := has_graph (word_path A h b)
  exact ⟨v,⟨l,h,b,g⟩,g⟩

theorem lawrence_independent (A : Matrix) (r t : Nat) (S : Mask) :
    Independent (circuits A r t) S ↔ weight S (t+1) ≤ r := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro g
    obtain ⟨l,a,b,c⟩ := pick_labels S (t+1) g
    obtain ⟨v,u,q⟩ := support_realized A (l:=l) (t:=t) (r:=r) ⟨a,by omega⟩ false
    apply h
    refine ⟨v,u,?_⟩
    rintro j ⟨s,eq⟩
    obtain ⟨i,hi,lbl,_⟩ := (q j s).mp eq
    change l i = j at lbl
    exact lbl ▸ c i hi
  · rintro bound ⟨v,⟨l,a,b,g⟩,sub⟩
    have low := restrict_cost l r t a S
    have all : ∀ i, i < r+1 → S (l i) = true := fun i h => sub _ ⟨_,g.atPos (Nat.le_of_lt_succ h)⟩
    rw [weight_congr _ (fun _ => true) _ all,unit_weight] at low
    omega

theorem lawrence_uniform (A : Matrix) (h : r ≤ t+1) :
    UniformRank (lawrence A r t).circuits r t :=
  ⟨h,lawrence_independent A r t⟩

theorem uniform_rank {C : Family} (h : UniformRank C r t) : Rank C r t := by
  let S : Mask := fun i => decide (i < r)
  have e : weight S (t+1) = r := by
    rw [weight_tail S h.1 (by intro i hi; simp [S,show ¬i < r by omega])]
    rw [weight_congr _ (fun _ => true) _ (by intro i hi; simp [S,hi]),unit_weight]
  exact ⟨fun s a => (h.2 s).mp a,S,(h.2 S).mpr (by omega),e⟩

theorem lawrence_rank (A : Matrix) (h : r ≤ t+1) :
    Rank (lawrence A r t).circuits r t := uniform_rank (lawrence_uniform A h)

#print axioms support_realized
#print axioms lawrence_independent
#print axioms lawrence_uniform
#print axioms lawrence_rank
end SAIL.Lawrence.OM
