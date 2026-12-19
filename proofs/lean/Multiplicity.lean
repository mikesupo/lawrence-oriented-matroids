/- Enumeration in fixed label order. The count predicates are actual scores. -/
import Theorem
import Fibers
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

def triangle : Nat → Nat
 | 0 => 0
 | n+1 => triangle n + n

theorem triangle_base (u k : Nat) : triangle (u+1-k) = triangle (u-k) + (u-k) := by
  by_cases h : k ≤ u
  · rw [show u+1-k=u-k+1 by omega,triangle]
  · rw [show u+1-k=0 by omega,show u-k=0 by omega]; rfl

theorem triangle_cut (n m : Nat) :
    triangle (n+m+1) = triangle (m+1) + triangle (n+1) + n*m := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    rw [show n+1+m+1=n+m+1+1 by omega,triangle,ih,triangle.eq_2 (n+1),Nat.succ_mul]
    omega

theorem total_bits {r t : Nat} (a : 1 ≤ r) (h : r ≤ t) :
    bits (cfg r t) t = (r-1)*(t-r) := by
  let c := cfg r t
  have run (u j : Nat) (e : j+u=t) :
      bits c u + triangle j + triangle (t-(r-1)) + triangle (t-(t-r)) =
      triangle t + triangle (j-(r-1)) + triangle (j-(t-r)) := by
    induction u generalizing j with
    | zero => simp only [Nat.add_zero] at e; subst j; simp [bits]
    | succ u ih =>
      have eq := ih (j+1) (by omega)
      rw [triangle_base,triangle_base (j) (t-r),triangle.eq_2 j] at eq
      have w : width c j + (j-(r-1)) + (j-(t-r)) = j := by
        simp only [width,hi,lo,c,cfg_r,cfg_t]; omega
      rw [bits,show c.t-(u+1)=j by change t-(u+1)=j; omega]
      omega
  have eq := run t 0 (Nat.zero_add _)
  have g := triangle_cut (r-1) (t-r)
  rw [show r-1+(t-r)+1=t by omega,show r-1+1=r by omega] at g
  simp only [Nat.zero_sub,triangle,show t-(r-1)=t-r+1 by omega,show t-(t-r)=r by omega] at eq
  change bits c t = _
  rw [triangle.eq_2 (t-r)] at g
  omega

theorem catalog_size {r t : Nat} (a : 1 ≤ r) (h : r ≤ t) :
    (catalog r t).length = 2^((r-1)*(t-r)) := by
  rw [catalog,universe_size,total_bits a h]

theorem top_count {r t : Nat} (a : 6 ≤ r) (b : r ≤ 17) (g : r+1 ≤ t) :
    howMany r t (fun A => F r t A = F r t positive) = 2^(t-2) := by
  rw [← fiber (r:=r) (t:=t) (by omega) g (fun _ _ => False)]
  apply many_congr
  intro A
  have h : F r t A = F r t positive ↔ UniformBoard (cfg r t) A :=
    (all_first r (t+1) a b (by omega) A).2
  rw [h,← flat_iff]
  simp only [Flat,Shape,iff_false]

theorem next_count {r t : Nat} (a : 6 ≤ r) (b : r ≤ 17) (g : r+2 ≤ t) :
    howMany r t (fun A => F r t A = F r t positive - delta r) = 2^(t-1) := by
  let P := fun A => Shape r t A (N r)
  let Q := fun A => Shape r t A (R r t)
  have h (A : Matrix) : F r t A = F r t positive - delta r ↔ P A ∨ Q A := by
    have h' : F r t A = F r t positive - delta r ↔ SingleChange (cfg r t) A :=
      (all_extrema r (t+1) a b (by omega)).secondIff A
    exact h'.trans (single_iff a g _).symm
  have ex (A : Matrix) (x : P A) (y : Q A) : False := by
    obtain ⟨i,j,p,n⟩ := (positions a g).1
    have z := (y i j p).mp ((x i j p).mpr n)
    by_cases e : r = 6 <;> simp [N,R,e] at n z <;> omega
  rw [many_congr _ _ h,many_sum P Q ex]
  have v : r+1 ≤ t := by omega
  unfold P Q
  rw [fiber (by omega) v,fiber (by omega) v,show t-1=t-2+1 by omega,Nat.pow_succ]
  omega

theorem smallest (r : Nat) (a : 6 ≤ r) :
    howMany r r (fun A => F r r A = F r r positive) = 1 := by
  have eq (A : Matrix) : F r r A = F r r positive := by
    apply board_count
    intro i j b c d; omega
  unfold howMany
  rw [← List.countP_eq_length_filter]
  refine Eq.trans (List.countP_eq_length.mpr ?_) (show (catalog r r).length = 1 by rw [catalog_size (by omega) (by omega)]; simp)
  intro l _
  exact @decide_eq_true _ (Classical.propDecidable _) (eq (realize l))

#print axioms fiber
#print axioms catalog_size
#print axioms next_count
end SAIL.Lawrence.Finite.Long
