/- Exact board descriptions without a status variable in the conclusion. -/
import Statement
set_option autoImplicit false
namespace SAIL.Lawrence.Finite

def uniformAt (c : Case) (A : Matrix) (j : Nat) : Prop :=
  constant c j (fun i => board A i j) = true

def exceptionAt (c : Case) (A : Matrix) (j : Nat) : Prop :=
  ¬ uniformAt c A j ∧
    (exceptAt c j (fun i => board A i j) (left c) = true ∨
     exceptAt c j (fun i => board A i j) (right c) = true)

def UniformBoard (c : Case) (A : Matrix) : Prop := ∀ j, j < c.t → uniformAt c A j

def SingleChange (c : Case) (A : Matrix) : Prop :=
  ∃ j, j < c.t ∧ exceptionAt c A j ∧ ∀ i, i < c.t → i ≠ j → uniformAt c A i

def single (k : Kind) := k = .first ∨ k = .second

theorem assoc (a b d : Kind) : combine (combine a b) d = combine a (combine b d) := by
  cases a <;> cases b <;> cases d <;> rfl

theorem route_left (c : Case) (j : Nat) (k : Kind) (l : List Gap) :
    route c j k l = combine k (route c j .flat l) := by
  induction l generalizing j k with
  | nil => cases k <;> rfl
  | cons h t ih =>
    rw [route,route,ih _ (combine k _),assoc]
    rw [ih _ (combine .flat _)]
    simp only [combine]

def sectionKind (c : Case) (A : Matrix) (j u : Nat) :=
  route c j .flat (seqG A j u)
def atGap (c : Case) (A : Matrix) (j : Nat) := mark c j (fun i => board A i j)

theorem section_step (c : Case) (A : Matrix) (j u : Nat) :
    sectionKind c A j (u+1) = combine (atGap c A j) (sectionKind c A (j+1) u) := by
  unfold sectionKind
  rw [seqG,route,route_left]
  simp only [combine]
  rfl

theorem combine_flat (a b : Kind) :
    combine a b = .flat ↔ a = .flat ∧ b = .flat := by
  cases a <;> cases b <;> simp [combine]

theorem combine_single (a b : Kind) :
    single (combine a b) ↔ (single a ∧ b = .flat) ∨ (a = .flat ∧ single b) := by
  cases a <;> cases b <;> simp [single,combine]

theorem mark_flat (c : Case) (A : Matrix) (j : Nat) :
    atGap c A j = .flat ↔ uniformAt c A j := by
  unfold atGap uniformAt mark
  split <;> simp_all
  split <;> simp_all <;> split <;> simp_all

theorem mark_single (c : Case) (A : Matrix) (j : Nat) :
    single (atGap c A j) ↔ exceptionAt c A j := by
  unfold single atGap exceptionAt uniformAt mark
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem uniform_range (c : Case) (A : Matrix) (j u : Nat) :
    sectionKind c A j u = .flat ↔ ∀ i, j ≤ i → i < j+u → uniformAt c A i := by
  induction u generalizing j with
  | zero => exact ⟨fun _ _ _ _ => by omega,fun _ => rfl⟩
  | succ u ih =>
    rw [section_step,combine_flat,mark_flat,ih]
    constructor
    · rintro ⟨h,t⟩ i a b
      by_cases e : j = i
      · subst i; exact h
      · exact t i (by omega) (by omega)
    · intro h
      exact ⟨h j (by omega) (by omega),fun i a b => h i (by omega) (by omega)⟩

theorem single_range (c : Case) (A : Matrix) (j u : Nat) :
    single (sectionKind c A j u) ↔ ∃ i, j ≤ i ∧ i < j+u ∧ exceptionAt c A i ∧
      ∀ k, j ≤ k → k < j+u → k ≠ i → uniformAt c A k := by
  induction u generalizing j with
  | zero =>
    constructor
    · intro h; change single .flat at h; simp [single] at h
    · rintro ⟨i,a,b,_⟩; omega
  | succ u ih =>
    rw [section_step,combine_single,mark_single,mark_flat,uniform_range,ih]
    constructor
    · rintro (⟨h,hv⟩|⟨h,i,a,b,e,d⟩)
      · exact ⟨j,by omega,by omega,h,fun k l m f => hv _ (by omega) (by omega)⟩
      · refine ⟨i,by omega,by omega,e,?_⟩
        intro k l m f
        by_cases z : k = j
        · subst k; exact h
        · exact d _ (by omega) (by omega) f
    · rintro ⟨i,a,b,e,d⟩
      by_cases z : i = j
      · subst i
        exact Or.inl ⟨e,fun k l m => d k (by omega) (by omega) (by omega)⟩
      · exact Or.inr ⟨d j (by omega) (by omega) (by omega),i,by omega,by omega,e,
          fun k l m f => d _ (by omega) (by omega) f⟩

theorem geometric (r n : Nat) (v : Result r n) (A : Matrix) :
    (count A r (n-1) 2 = 2*alt r n ↔ UniformBoard (mk r n) A) ∧
    (count A r (n-1) 2 = 2*alt r n - delta r ↔ SingleChange (mk r n) A) := by
  let c := mk r n
  have h := v.exactScores A
  have e : 2*alt r n - delta r = 2*c.low := by
    rw [← v.strictGap.1,Nat.add_sub_cancel]
  rw [e]
  refine ⟨h.2.1.trans ?_,h.2.2.1.trans ?_⟩
  · simpa only [Nat.zero_le,forall_const, true_implies,Nat.zero_add,UniformBoard] using
      uniform_range c A 0 c.t
  · change single (sectionKind c A 0 c.t) ↔ SingleChange c A
    simpa [SingleChange] using single_range c A 0 c.t
end SAIL.Lawrence.Finite
