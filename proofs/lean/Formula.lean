/- Long-range maximum as an explicit sum of entries of Pascal's triangle. -/
import AllSizes
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

def grow (d : Nat) : List Nat → List Nat
  | [] => [d]
  | x::xs => (d+x) :: grow x xs

def row : Nat → List Nat
  | 0 => [1]
  | t+1 => grow 0 (row t)

def pick (l : List Nat) (k : Nat) := (l[k]?).getD 0
def choose (t k : Nat) := pick (row t) k

theorem grow_rest (l : List Nat) (x j : Nat) :
    pick (grow x l) (j+1) = pick l j + pick l (j+1) := by
  induction l generalizing j x with
  | nil => simp [pick,grow]
  | cons y l ih =>
    cases j with
    | zero => cases l <;> simp [pick,grow]
    | succ j => exact ih y j

theorem choose_zero (t : Nat) : choose t 0 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold choose at *
    rw [row]; generalize row t = l at *
    cases l <;> simp [pick,grow] at * <;> assumption

theorem choose_empty (j : Nat) : choose 0 (j+1) = 0 := by simp [choose,row,pick]
theorem choose_pascal (t j : Nat) :
    choose (t+1) (j+1) = choose t j + choose t (j+1) := grow_rest (row t) 0 j

def partialSum (t : Nat) : Nat → Nat
  | 0 => choose t 0
  | d+1 => partialSum t d + choose t (d+1)

theorem sum_step (t d : Nat) :
    partialSum (t+1) (d+1) = partialSum t (d+1) + partialSum t d := by
  induction d with
  | zero => simp only [partialSum,choose_zero,choose_pascal]; omega
  | succ d ih =>
    rw [partialSum,ih,choose_pascal,partialSum.eq_2 t (d+1),partialSum.eq_2 t d]; omega

def boundary (r : Nat) := headN (coeff r false) == partialSum (start r) (r-5)
theorem anchors : (List.range 12).all (fun i => boundary (i+6)) = true := by native_decide

theorem formula (t r : Nat) (a : 5 ≤ r) (b : r ≤ 17) (u : start r ≤ t) :
    M r t = 2 * partialSum t (r-5) := by
  induction t generalizing r with
  | zero => unfold start at u; omega
  | succ t ih =>
    by_cases e : r = 5
    · subst r
      rw [fifth,show 5-5=0 by rfl,partialSum,choose_zero]
    by_cases v : t+1 = start r
    · have ok := List.all_eq_true.mp anchors (r-6) (List.mem_range.mpr (by omega))
      change boundary (r-6+6) = true at ok
      rw [show r-6+6=r by omega,boundary,beq_iff_eq] at ok
      rw [v,M,Nat.sub_self,series,ok]
    have w : start r ≤ t := by omega
    rw [pascal (by omega) b w,ih r a b w, ih (r-1) (by omega) (by omega) (by unfold start at *; omega)]
    have add := sum_step t (r-1-5)
    rw [show r-1-5+1=r-5 by omega] at add
    rw [add,Nat.mul_add]

theorem long_formula (r n : Nat) (a : 6 ≤ r) (b : r ≤ 17) (g : 2*r ≤ n+3) :
    scoreOf r n positive = 2 * partialSum (n-1) (r-5) := by
  have h : start r ≤ n-1 := by unfold start; omega
  exact (flat_score a b h (positive_flat r (n-1))).trans (formula _ _ (by omega) b h)

theorem hundred : Extremal 17 100 2135837288872032 2135837288871850 := by
  have e := all_extrema 17 100 (by decide) (by decide) (by decide)
  have x : 2 * partialSum (100-1) (17-5) = 2135837288872032 := by decide +kernel
  rw [long_formula 17 100 (by decide) (by decide) (by decide),x] at e
  exact e

#print axioms long_formula
#print axioms hundred
end SAIL.Lawrence.Finite.Long
