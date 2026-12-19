/-
The two leading equivalence classes. Every construction through
classify_from_ranking is independent of the finite search calculations.
-/
import Normalize
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long.Signed

variable {r t n : Nat} {A B : Matrix}

/-- Canonical runner-up, a single nonzero bit at (2,3) in rank 6,
    or at (r−2,r−1) in higher ranks. -/
def standardSecond (r : Nat) := oneCell (nearRow r) (nearCol r)

theorem flat_to_standard (h : Flat r t A) : Iso r t A positive := by
  have same : Match r t A positive := by
    intro i j p
    exact iff_of_false (h i j p) (positive_flat r t i j p)
  exact normalize_to same 0 (Nat.zero_le _) (fun _ _ _ _ => rfl)

theorem near_to_standard (a : 6 ≤ r) (b : r+2 ≤ t) (h : Shape r t A (N r)) :
    Iso r t A (standardSecond r) := by
  have u : nearCol r + 1 ≤ t := by unfold nearCol; split <;> omega
  apply normalize_to (match_of_shape h (witness_shape a b)) (nearCol r + 1) u
  intro i j _ ne
  apply Bool.eq_false_iff.mpr
  intro hi
  have e := (oneCell_board _ _ _ _).mp hi
  omega

theorem single_to_standard (a : 6 ≤ r) (b : r+2 ≤ t) (h : Single r t A) :
    Iso r t A (standardSecond r) := by
  rcases h with x|x
  · exact near_to_standard a b x
  · exact (reversal r t A).trans (near_to_standard a b (far_turn x))

theorem uniform_orbit (h : UniformBoard (mk r n) A) (g : 0 < n) : Iso r (n-1) A positive := by
  cases n with
  | zero => omega
  | succ t => exact flat_to_standard ((flat_iff _ _ _).mpr h)

theorem second_orbit (a : 6 ≤ r) (b : r+3 ≤ n) (h : SingleChange (mk r n) A) :
    Iso r (n-1) A (standardSecond r) := by
  cases n with
  | zero => omega
  | succ t =>
    have c : r+2 ≤ t := by omega
    exact single_to_standard a c ((single_iff a c _).mpr h)

/-- The ordered classification and its quotient by signed permutations. -/
structure Classification (r n : Nat) : Prop where
  ranking : Ranking r n
  top : ∀ A, scoreOf r n A = scoreOf r n positive ↔ Iso r (n-1) A positive
  second : r+3 ≤ n → ∀ A,
    scoreOf r n A = scoreOf r n positive - delta r ↔ Iso r (n-1) A (standardSecond r)
  separated : r+3 ≤ n → ¬ Iso r (n-1) positive (standardSecond r)
  exhaustive : r+3 ≤ n → ∀ A,
    scoreOf r n positive - delta r ≤ scoreOf r n A ↔
      Iso r (n-1) A positive ∨ Iso r (n-1) A (standardSecond r)

theorem classify_from_ranking (a : 6 ≤ r) (g : r+1 ≤ n) (h : Ranking r n) :
    Classification r n := by
  have top (A : Matrix) : scoreOf r n A = scoreOf r n positive ↔ Iso r (n-1) A positive :=
    ⟨fun e => uniform_orbit ((h.first A).2.mp e) (by omega),fun e => e.score 2⟩
  have value (b : r+3 ≤ n) :
      scoreOf r n (standardSecond r) = scoreOf r n positive - delta r := by
    apply ((h.two b).secondIff _).mpr
    cases n with
    | zero => omega
    | succ t =>
      have c : r+2 ≤ t := by omega
      exact (single_iff a c _).mp (.inl (witness_shape a c))
  have second (b : r+3 ≤ n) (A : Matrix) :
      scoreOf r n A = scoreOf r n positive - delta r ↔ Iso r (n-1) A (standardSecond r) :=
    ⟨fun e => second_orbit a b (((h.two b).secondIff A).mp e),
      fun e => Eq.trans (e.score 2) (value b)⟩
  refine ⟨h,top,second,?_,?_⟩
  · intro b iso
    have eq := (second b positive).mpr iso
    exact Nat.ne_of_lt (h.two b).strict eq.symm
  · intro b A
    rw [← top,← second b]
    have up := (h.first A).1
    have mid := (h.two b).noIntermediate A
    omega

theorem Classification.same_class (h : Classification r n) (b : r+3 ≤ n)
    (u : scoreOf r n positive - delta r ≤ scoreOf r n A)
    (v : scoreOf r n positive - delta r ≤ scoreOf r n B) :
    Iso r (n-1) A B ↔ scoreOf r n A = scoreOf r n B := by
  refine ⟨fun e => e.score 2,?_⟩
  intro eq
  rcases (h.exhaustive b A).mp u with first|second
  · exact first.trans ((h.top B).mp (eq.symm.trans ((h.top A).mpr first))).symm
  · have ever := (h.exhaustive b B).mp v
    rcases ever with first|other
    · exact False.elim (h.separated b (first.symm.trans
        ((h.second b B).mp (eq.symm.trans ((h.second b A).mpr second)))))
    · exact second.trans other.symm

/-- Final all-sizes theorem, in labels rather than gaps. -/
theorem two_classes (r n : Nat) (a : 6 ≤ r) (b : r ≤ 17) (g : r+1 ≤ n) :
    Classification r n :=
  classify_from_ranking a g (all_sizes r n a b g)

#print axioms flat_to_standard
#print axioms single_to_standard
#print axioms classify_from_ranking
#print axioms Classification.same_class
#print axioms two_classes
end SAIL.Lawrence.Finite.Long.Signed
