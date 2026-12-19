/-
The two largest counts of 2-neighborly reorientations in Lawrence oriented matroids.
Michael S. Moniz • S.A.I.L. Research • Induction supplement 0.3
Main entry points in the manuscript's label convention n, with t = n−1.
-/
import Multiplicity
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

noncomputable def multiplicity (r n v : Nat) :=
  howMany r (n-1) (fun A => scoreOf r n A = v)

structure Ranking (r n : Nat) : Prop where
  first : ∀ A, scoreOf r n A ≤ scoreOf r n positive ∧
    (scoreOf r n A = scoreOf r n positive ↔ UniformBoard (mk r n) A)
  count_first : multiplicity r n (scoreOf r n positive) = if n = r+1 then 1 else 2^(n-3)
  two : r+3 ≤ n → Extremal r n (scoreOf r n positive) (scoreOf r n positive - delta r)
  count_second : r+3 ≤ n → multiplicity r n (scoreOf r n positive - delta r) = 2^(n-2)
  distinct : (catalog r (n-1)).Nodup
  total : (catalog r (n-1)).length = 2^((r-1)*(n-r-1))

theorem all_sizes (r n : Nat) (a : 6 ≤ r) (b : r ≤ 17) (g : r+1 ≤ n) : Ranking r n := by
  refine ⟨all_first r n a b g,?_,all_extrema r n a b,?_,no_duplicates _ _,?_⟩
  · split
    next e => subst n; exact smallest _ a
    next e =>
      rw [show n-3=n-1-2 by omega]
      exact top_count (t:=n-1) a b (by omega)
  · intro w
    rw [show n-2=n-1-1 by omega]
    exact next_count (t:=n-1) a b (by omega)
  · rw [catalog_size (by omega) (by omega),show n-1-r=n-r-1 by omega]

theorem rank_six (n : Nat) (g : 9 ≤ n) : Extremal 6 n (2*n) (2*n-4) := by
  have h := all_extrema 6 n (by decide) (by decide) g
  have eq : scoreOf 6 n positive = 2*n := by
    change F 6 (n-1) positive = _
    have v : coeff 6 false = [9,1] := by native_decide
    rw [flat_score (by decide) (by decide) (by unfold start; omega) (positive_flat _ _),M,v,nine,
        show start 6=8 by rfl]
    omega
  rw [eq] at h; exact h

theorem million : Extremal 6 1000000 2000000 1999996 :=
  rank_six 1000000 (by decide)

#print axioms all_sizes
#print axioms million
#print axioms endpoint
#print axioms F_turn
#print axioms five_upper
#print axioms forced_shape
#print axioms single_iff
end SAIL.Lawrence.Finite.Long
