/- Extremal theorem • Michael S. Moniz • S.A.I.L.
   Statement in the manuscript's units, relative to the actual count
   on the all-positive representation of the alternating matroid. -/
import Structure
set_option autoImplicit false
namespace SAIL.Lawrence.Finite

noncomputable def scoreOf (r n : Nat) (A : Matrix) := count A r (n-1) 2

structure Extremal (r n : Nat) (M S : Nat) : Prop where
  alternating : scoreOf r n positive = M
  gap : S + delta r = M
  strict : S < M
  attained : ∃ A, scoreOf r n A = S
  upper : ∀ A, scoreOf r n A ≤ M
  noIntermediate : ∀ A, scoreOf r n A < M → scoreOf r n A ≤ S
  firstIff : ∀ A, scoreOf r n A = M ↔ UniformBoard (mk r n) A
  secondIff : ∀ A, scoreOf r n A = S ↔ SingleChange (mk r n) A

theorem positive_uniform (c : Case) : UniformBoard c positive := by
  intro j _
  apply (constant_iff c j _).mpr
  intro i _ _
  rfl

theorem in_paper_units (r n : Nat) (v : Result r n) :
    Extremal r n (2*alt r n) (2*alt r n - delta r) := by
  have eq := v.strictGap.1
  have small := v.strictGap.2
  have lt : 2*(mk r n).low < 2*alt r n := Nat.mul_lt_mul_of_pos_left small (by decide)
  refine ⟨(geometric r n v positive).1.mpr (positive_uniform _), by omega,
    by omega, v.nextExists, fun A => (v.exactScores A).1, ?_,
    fun A => (geometric r n v A).1, fun A => (geometric r n v A).2⟩
  intro A h
  have nonflat : family (mk r n) A ≠ .flat :=
    fun e => (Nat.ne_of_lt h) ((v.exactScores A).2.1.mpr e)
  have less := (v.exactScores A).2.2.2.1 nonflat
  change scoreOf r n A ≤ 2 * (mk r n).low at less
  omega

theorem relative_to_alternating (r n : Nat) (v : Result r n) :
    Extremal r n (scoreOf r n positive) (scoreOf r n positive - delta r) := by
  have h := in_paper_units r n v
  rw [h.alternating]
  exact h

#print axioms relative_to_alternating
end SAIL.Lawrence.Finite
