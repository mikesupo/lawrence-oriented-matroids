/- The exceptional rank-six case. A second end defect has exact loss eight. -/
import Realize
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

def both (t : Nat) : Tape := fun j =>
  if j = t-4 then stripe 2 else pattern 6 true j
def double (t : Nat) (A : Matrix) :=
  Shape 6 t A (fun i j => N 6 i j ∨ R 6 t i j)

theorem double_colors (t : Nat) : Colors (both t) := by
  intro j b i
  simp only [baseBits,both]
  split
  · simp [cell_stripe]
  · exact pattern_colors 6 true j b i

theorem double_changes {t i j : Nat} (a : 10 ≤ t) (p : Pair 6 t i j) :
    Changes (both t) i j ↔ N 6 i j ∨ R 6 t i j := by
  by_cases c : j = t-4
  · unfold Pair at p
    simp [Changes,baseBits,both,c,stripe_change,N,R]
    omega
  · have e : Changes (both t) i j ↔ Changes (pattern 6 true) i j := by
      simp [Changes,baseBits,both,c]
    rw [e,change_near p]; simp [R,c]

theorem double_short {t : Nat} (a : 10 ≤ t) (u : t < 12) (b : Mask) :
    payoff 6 root (emit (both t) b 0 t) = t-3 := by
  have ok : test 6 (both t) (fun p => mass 6 p == t-3) 0 t root = true := by
    have e : t = 10 ∨ t = 11 := by omega
    rcases e with rfl|rfl <;> decide +kernel
  obtain ⟨p,h,v⟩ := test_ok b [] ok
  rw [List.append_nil] at v
  rw [v]; exact eq_of_beq h

theorem equal_before (t j k : Nat) (b : Mask) (a : j+k ≤ t-4) :
    emit (both t) b j k = emit (pattern 6 true) b j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [emit,emit,ih (j+1) (by omega)]
    simp only [both,if_neg (show j ≠ t-4 by omega)]

def ending (w x y z : Bool) : List Gap := [stripe 2 w, plain x, plain y, plain z]

theorem end4 (t : Nat) (b : Mask) (a : 12 ≤ t) :
    emit (both t) b (t-4) 4 =
      ending (b (t-4)) (b (t-4+1)) (b (t-4+1+1)) (b (t-4+1+1+1)) := by
  have k : t-4+1 ≠ 3 := by omega
  have l : t-4+1+1 ≠ 3 := by omega
  have m : t-4+1+1+1 ≠ 3 := by omega
  simp [emit,ending,both,pattern,nearCol,k,l,m,show t-4+2 ≠ 3 by omega,show t-4+3 ≠ 3 by omega, show t-4 ≠ 2 by omega,show t-4 ≠ 1 by omega, show t-4 ≠ 0 by omega,show t-4+1+1 ≠ t-4 by omega,show t-4+1+1+1 ≠ t-4 by omega]

theorem end_check (w x y z : Bool) :
    co 6 (ending w x y z) (ladder 6 true) = [9,1] := by
  have h : [false,true].all (fun a => [false,true].all (fun d => [false,true].all (fun e =>
    [false,true].all (fun f => co 6 (ending a d e f) (ladder 6 true) == [9,1])))) = true := by decide +kernel
  have mem (v : Bool) : v ∈ [false,true] := by cases v <;> simp
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h w (mem w)) x (mem x)) y (mem y)) z (mem z))

theorem nine (n : Nat) : series [9,1] n = 9+n := by
  have unit (k : Nat) : series [1] k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [series,show [1].tail = ([] : List Nat) by rfl,series_nil,ih]
  induction n with
  | zero => rfl
  | succ n ih => rw [series,show [9,1].tail = [1] by rfl,unit,ih]; omega

theorem double_long (t : Nat) (b : Mask) (a : 12 ≤ t) :
    payoff 6 root (emit (both t) b 0 t) = t-3 := by
  have sp := emit_split (both t) b 0 (t-4) 4
  rw [Nat.zero_add,show t-4+4=t by omega] at sp
  rw [sp,equal_before _ _ _ _ (by omega),end4 _ _ a]
  have sm := emit_split (pattern 6 true) b 0 8 (t-12)
  rw [Nat.zero_add,show 8+(t-12)=t-4 by omega,after 6 true 8 (t-12) b (by decide)] at sm
  rw [sm,List.append_assoc]
  obtain ⟨e,g⟩ := seeded (r:=6) (by decide) (by decide) true
  let l := ending (b (t-4)) (b (t-4+1)) (b (t-4+1+1)) (b (t-4+1+1+1))
  obtain ⟨p,u,v⟩ := test_ok b (emit (fun _ => plain) b 8 (t-12) ++ l) g
  have h : p = headP (ladder 6 true) := eq_of_beq u
  rw [h,chain_eval _ _ _ _ _ _ e] at v
  unfold l at v
  rw [end_check,nine] at v
  exact v.trans (by omega)

theorem double_bound {t : Nat} (a : 10 ≤ t) (A : Matrix) (s : double t A) :
    F 6 t A + 8 = M 6 t := by
  obtain ⟨b,h⟩ := get_colors 6 t A _ (double_colors t)
    (fun i j p => (s i j p).trans (double_changes a p).symm)
  have c : coeff 6 false = [9,1] := by decide +kernel
  have e : payoff 6 root (emit (both t) b 0 t) = t-3 := by
    by_cases k : t < 12
    · exact double_short a k b
    · exact double_long t b (by omega)
  rw [h,e,M,c,nine,show start 6 = 8 by rfl]
  omega

#print axioms double_bound
end SAIL.Lawrence.Finite.Long
