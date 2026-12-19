/-
S.A.I.L. Research • Michael S. Moniz
Formal finite statement for the two largest counts, k = 2.
The finite grid enters only in grid_census. No extremal induction here.
-/
import Tallies
set_option autoImplicit false
namespace SAIL.Lawrence.Finite

theorem grid_bits (r n : Nat) (a : inScope r n) :
    bits (mk r n) (n-1) = (r-1)*(n-r-1) := by
  have all : grid.all (fun p => decide (bits (mk p.1 p.2) (p.2-1) =
      (p.1-1)*(p.2-p.1-1))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all (r,n) ((grid_spec r n).mpr a))

/-- A portable statement for a single grid point. -/
structure Result (r n : Nat) : Prop where
  exactScores : ∀ A : Matrix, Classified (mk r n) A
  bestExists : ∃ A, count A r (n-1) 2 = 2*alt r n
  nextExists : ∃ A, count A r (n-1) 2 = 2*alt r n - delta r
  strictGap : 2*(mk r n).low + delta r = 2*alt r n ∧ (mk r n).low < alt r n
  distinct : (boards (mk r n) (n-1)).Nodup
  coverage : (boards (mk r n) (n-1)).length = 2^((r-1)*(n-r-1))
  winners : (boards (mk r n) (n-1)).countP
    (fun l => tag (mk r n) l == .flat) = 2^(n-3)
  runners : (boards (mk r n) (n-1)).countP
    (fun l => tag (mk r n) l == .first || tag (mk r n) l == .second) = 2^(n-2)

theorem conclude (r n : Nat) (bounds : inScope r n) (pass : Verified (mk r n)) : Result r n := by
  let c := mk r n
  obtain ⟨B,hB⟩ := inhabited_class c pass .flat (by decide)
  obtain ⟨D,hD⟩ := inhabited_class c pass .first (by decide)
  have counts := multiplicities c pass
  have high : c.high = alt r n := rfl
  have ct : c.t = n-1 := rfl
  have cr : c.r = r := rfl
  have big : 3 ≤ n := by unfold inScope at bounds; omega
  refine ⟨classify _ pass, ⟨B,?_⟩,⟨D,?_⟩,⟨pass.2.2.1,pass.2.1⟩,no_duplicates _ _,?_,?_,?_⟩
  · exact (classify c pass B).2.1.mpr hB
  · have e := (classify c pass D).2.2.1.mpr (.inl hD)
    have h : 2*c.low + delta c.r = 2*c.high := pass.2.2.1
    rw [ct,cr] at e
    rw [high,cr] at h
    omega
  · rw [universe_size,grid_bits r n bounds]
  · rw [show n-3 = c.t-2 by omega]; exact counts.1
  · rw [show n-2 = c.t-2+1 by omega,Nat.pow_succ,Nat.mul_comm]; exact counts.2

#print axioms grid_bits
#print axioms conclude
end SAIL.Lawrence.Finite
