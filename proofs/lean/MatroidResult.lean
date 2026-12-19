/-
Transfer the extremal theorem to abstract oriented matroids of Lawrence
type, including copies under arbitrary signed label permutations.
-/
import Dictionary
set_option autoImplicit false
namespace SAIL.Lawrence.OM
open Finite Finite.Long Finite.Long.Signed

/-- The representation hypothesis is explicit and allows any signed copy. -/
def IsLawrence (r t : Nat) (C : Family) : Prop :=
  ∃ A, Equivalent t C (circuits A r t)

variable {r t n : Nat} {C D : Family}

theorem represented (A : Matrix) (r t : Nat) : IsLawrence r t (circuits A r t) :=
  ⟨A,Equivalent.refl _ _⟩

theorem IsLawrence.laws (h : IsLawrence r t C) : Axioms t C := by
  obtain ⟨A,p,s,m⟩ := h
  exact m.laws (lawrence_axioms A r t)

theorem IsLawrence.uniform (h : IsLawrence r t C) (b : r ≤ t+1) : UniformRank C r t := by
  obtain ⟨A,m⟩ := h
  exact m.uniform (lawrence_uniform A b)

theorem score_matrix (A : Matrix) (r n : Nat) :
    score (circuits A r (n-1)) (n-1) 2 = scoreOf r n A :=
  abstract_score _ _ _ _

noncomputable def maximum (r n : Nat) := score (circuits positive r (n-1)) (n-1) 2
noncomputable def runner (r n : Nat) := score (circuits (standardSecond r) r (n-1)) (n-1) 2

/-- All quantities below are defined on sign vectors on the label set.
    The two specified representatives are themselves abstract oriented matroids. -/
structure AbstractResult (r n : Nat) : Prop where
  valid : ∀ C, IsLawrence r (n-1) C → Axioms (n-1) C ∧ UniformRank C r (n-1) ∧ Rank C r (n-1)
  upper : ∀ C, IsLawrence r (n-1) C → score C (n-1) 2 ≤ maximum r n
  top : ∀ C, IsLawrence r (n-1) C → (score C (n-1) 2 = maximum r n ↔
    Equivalent (n-1) C (lawrence positive r (n-1)).circuits)
  gap : r+3 ≤ n → runner r n + delta r = maximum r n
  strict : r+3 ≤ n → runner r n < maximum r n
  noIntermediate : r+3 ≤ n → ∀ C, IsLawrence r (n-1) C →
    score C (n-1) 2 < maximum r n → score C (n-1) 2 ≤ runner r n
  second : r+3 ≤ n → ∀ C, IsLawrence r (n-1) C → (score C (n-1) 2 = runner r n ↔
    Equivalent (n-1) C (lawrence (standardSecond r) r (n-1)).circuits)
  separated : r+3 ≤ n → ¬ Equivalent (n-1) (lawrence positive r (n-1)).circuits
    (lawrence (standardSecond r) r (n-1)).circuits
  same : r+3 ≤ n → ∀ C D, IsLawrence r (n-1) C → IsLawrence r (n-1) D →
    runner r n ≤ score C (n-1) 2 → runner r n ≤ score D (n-1) 2 →
    (Equivalent (n-1) C D ↔ score C (n-1) 2 = score D (n-1) 2)

theorem pull_equiv {A B : Matrix} (ha : Equivalent t C (circuits A r t))
    (hb : Equivalent t D (circuits B r t)) :
    Equivalent t C D ↔ Iso r t A B := by
  rw [← equivalent_iff]
  exact ⟨fun e => (ha.symm.trans e).trans hb,fun e => (ha.trans e).trans hb.symm⟩

theorem from_classification (g : r+1 ≤ n) (h : Classification r n) : AbstractResult r n := by
  have maxeq : maximum r n = scoreOf r n positive := score_matrix _ _ _
  have nextEq (b : r+3 ≤ n) : runner r n = scoreOf r n positive - delta r :=
    (score_matrix (standardSecond r) r n).trans ((h.second b _).mpr (Iso.refl _ _ _))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro C rep
    have u := rep.uniform (by omega)
    exact ⟨rep.laws,u,uniform_rank u⟩
  · rintro C ⟨A,m⟩
    rw [m.score_eq,score_matrix,maxeq]
    exact (h.ranking.first A).1
  · rintro C ⟨A,m⟩
    rw [m.score_eq,score_matrix,maxeq,h.top]
    exact (pull_equiv m (Equivalent.refl (circuits positive r (n-1)) _)).symm
  · intro b
    rw [nextEq b,maxeq]
    exact (h.ranking.two b).gap
  · intro b
    rw [nextEq b,maxeq]
    exact (h.ranking.two b).strict
  · rintro b C ⟨A,m⟩
    rw [m.score_eq,score_matrix,nextEq b,maxeq]
    exact (h.ranking.two b).noIntermediate A
  · rintro b C ⟨A,m⟩
    rw [m.score_eq,score_matrix,nextEq b,h.second b]
    exact (pull_equiv m (Equivalent.refl (circuits (standardSecond r) r (n-1)) _)).symm
  · intro b eq
    exact h.separated b (equivalent_iff.mp eq)
  · rintro b C D ⟨A,m⟩ ⟨B,q⟩ u v
    rw [nextEq b,m.score_eq,score_matrix] at u
    rw [nextEq b,q.score_eq,score_matrix] at v
    rw [pull_equiv m q,m.score_eq,q.score_eq,score_matrix,score_matrix]
    exact h.same_class b u v

theorem abstract_extrema (r n : Nat) (a : 6 ≤ r) (b : r ≤ 17) (g : r+1 ≤ n) :
    AbstractResult r n :=
  from_classification g (two_classes r n a b g)

#print axioms IsLawrence.laws
#print axioms IsLawrence.uniform
#print axioms from_classification
#print axioms abstract_extrema
end SAIL.Lawrence.OM
