/- Deletion and contraction proved directly on the two difference branches. -/
import Extremal
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

noncomputable def F (r t : Nat) (A : Matrix) := count A r t 2

theorem cube_add (t : Nat) (f g : Mask → Nat) :
    cube t (fun x => f x + g x) = cube t f + cube t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [cube,cube.eq_2 f,cube.eq_2 g,← ih]
    apply congrArg (cube t); funext x; omega

theorem child_bound (r : Nat) (z : Five) (h : Gap) :
    fiveFlag (child z h false) r + fiveFlag (child z h true) r ≤
    fiveFlag z r + fiveFlag z (r-1) := by
  by_cases dead : fiveFlag z r = 0
  · rw [dead_child z r h false dead,dead_child z r h true dead]; omega
  have add (x : Nat) : (h x).toNat + (!h x).toNat = 1 := by cases h x <;> rfl
  have ga := add z.a
  have gb := add z.b
  have gc := add z.c
  have gd := add z.d
  have ge := add z.e
  simp only [fiveFlag,child,fiveStep,Bool.xor_false,Bool.xor_true,Bool.not_not] at *
  split <;> split <;> split <;> split <;> omega

theorem endpoint (r t : Nat) (A : Matrix) :
    F r (t+1) A ≤ F r t A + F (r-1) t A := by
  unfold F
  rw [count_five,count_five,count_five,← Nat.mul_add,← cube_add,cube]
  apply Nat.mul_le_mul_left
  apply cube_mono
  intro q
  unfold firstTest
  rw [append_child,append_child]
  exact child_bound _ _ _

theorem complementary (f : Mask) (n : Nat) :
    weight (fun i => f i ^^ false) n + weight (fun i => f i ^^ true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight, weight.eq_2 (fun i => f i ^^ true)]
    cases h : f n <;> simp only [Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true,
      Bool.toNat_true,Bool.toNat_false] at * <;> omega

theorem four_zero (t : Nat) (ht : 4 ≤ t) (A : Matrix) : F 4 t A = 0 := by
  classical
  have bad (B : Matrix) : ¬ Neighborly B 4 t 2 := by
    intro h
    have s : Support id 4 t := ⟨fun _ _ => Nat.lt_succ_self _, ht⟩
    have x := h id s false
    have y := h id s true
    have eq := complementary (sign B id 4) (4+1)
    omega
  unfold F count
  simp only [bad,if_false]
  generalize t+1 = n
  induction n with
  | zero => rfl
  | succ n ih => rw [cube]; exact ih

theorem five_base (A : Matrix) : F 5 6 A = 2 := by
  have h : SameBoard A (normalize ⟨5,6,1,0⟩ A) 5 6 :=
    fun i j a b d => (norm_bits ⟨5,6,1,0⟩ A i j (by simp [lo]; omega) (by simp [hi]; omega)).symm
  let c : Case := ⟨5,6,1,0⟩
  have ok : (census c).ok = true := by
    decide +kernel
  have flat : family c A = .flat := by
    apply (uniform_range c A 0 6).mpr
    intro j _ _
    apply (constant_iff c j _).mpr
    intro i a b
    have : i = lo c j := by simp [lo,hi,c] at a b ⊢; omega
    rw [this]
  have good := walk_good c c.t _ ok _ (norm_legal c A c.t 0 (by omega))
  rw [route_norm] at good
  change (grade c (family c A) _).ok = true at good
  rw [flat] at good
  simp only [grade,beq_iff_eq] at good
  unfold F
  rw [board_count h 2,score]
  change 2 * value c.r (seqG (normalize c A) 0 c.t) initial = 2
  rw [good]; rfl

theorem five_upper (t : Nat) (ht : 6 ≤ t) (A : Matrix) : F 5 t A ≤ 2 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t = 5
    · subst t; exact Nat.le_of_eq (five_base A)
    have l := endpoint 5 t A
    have v : F (5-1) t A = 0 := four_zero t (by omega) A
    have h := ih (by omega)
    omega
end SAIL.Lawrence.Finite.Long
