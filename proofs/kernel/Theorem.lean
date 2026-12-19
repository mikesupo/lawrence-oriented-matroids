/- The manuscript's two largest scores, with no upper bound on n. -/
import Induct
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

theorem long_extrema {r t : Nat} (a : 6 ≤ r) (b : r ≤ 8) (u : start r ≤ t) :
    Extremal r (t+1) (M r t) (M r t - delta r) := by
  have g : r+2 ≤ t := by unfold start at u; omega
  have pk := all_peak t r a b u
  have pos := (usable a b).2.2.2.2.2.1
  obtain ⟨W,w⟩ := occurs a g
  have e := single_score a b u w
  have step : M r t - delta r + delta r = M r t := by omega
  refine ⟨flat_score a b u (positive_flat _ _),step,by omega,⟨W,?_⟩,pk.upper,?_,?_,?_⟩
  · change F r t W = _; omega
  · intro A
    change F r t A < _ → F r t A ≤ _
    intro less
    have d := pk.drop A (fun f => (Nat.ne_of_lt less) (flat_score a b u f))
    omega
  · intro A
    change F r t A = M r t ↔ UniformBoard (cfg r t) A
    rw [← flat_iff]
    exact ⟨pk.maxOnly A,flat_score a b u⟩
  · intro A
    change F r t A = M r t - delta r ↔ SingleChange (cfg r t) A
    rw [← single_iff a g]
    constructor
    · intro q; apply pk.nextOnly A; omega
    · intro q; have := single_score a b u q; omega

theorem all_extrema (r n : Nat) (a : 6 ≤ r) (b : r ≤ 8) (g : r+3 ≤ n) :
    Extremal r n (scoreOf r n positive) (scoreOf r n positive - delta r) := by
  by_cases h : n+3 ≤ 2*r
  · exact Kernel.small_extrema r n ⟨a,by omega,g,Or.inl h⟩ b
  cases n with
  | zero => omega
  | succ t =>
    have e := long_extrema (r:=r) (t:=t) a b (by unfold start; omega)
    rw [e.alternating]; exact e

theorem tiny_flat (r t : Nat) (A : Matrix) (h : t ≤ r+1) : Flat r t A := by
  intro i j p
  unfold Pair at p
  omega

theorem all_first (r n : Nat) (a : 6 ≤ r) (b : r ≤ 8) (g : r+1 ≤ n) (A : Matrix) :
    scoreOf r n A ≤ scoreOf r n positive ∧
    (scoreOf r n A = scoreOf r n positive ↔ UniformBoard (mk r n) A) := by
  by_cases big : r+3 ≤ n
  · have h := all_extrema r n a b big; exact ⟨h.upper A,h.firstIff A⟩
  cases n with
  | zero => omega
  | succ t =>
    have f := tiny_flat r t A (by omega)
    have h : scoreOf r (t+1) A = scoreOf r (t+1) positive :=
      short_score a b (by unfold start; omega) f
    exact ⟨Nat.le_of_eq h,fun _ => (flat_iff _ _ _).mp f,fun _ => h⟩

#print axioms all_extrema
#print axioms all_first
end SAIL.Lawrence.Finite.Long
