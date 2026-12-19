/- The finite calculations build and check their own forward-difference witnesses. -/
import Flow
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

def start (r : Nat) := 2*r-4
def seed (r : Nat) (a : Bool) : Nat → Profile
  | 0 => root
  | t+1 => flow r (pattern r a t false) (seed r a t)

def subtractP (p q : Profile) : Profile :=
  p.filterMap fun (z,m) =>
    let v := m - (q.lookup z).getD 0
    if v = 0 then none else some (z,v)

def build (r : Nat) : Nat → Profile → List Profile
  | 0,_ => []
  | n+1,p => p :: build r n (subtractP (flow r (plain false) p) p)
def ladder (r : Nat) (a : Bool) := build r (r-4) (seed r a (start r))
def coeff (r : Nat) (a : Bool) := coefficients r (ladder r a)
def M (r t : Nat) := 2 * series (coeff r false) (t-start r)

def seedTest (r : Nat) (a : Bool) : Bool :=
  let L := ladder r a
  chain r L && test r (pattern r a) (fun p => p == headP L) 0 (start r) root

def bridgeTest (r : Nat) : Bool :=
  let x := coeff r false
  let y := coeff r true
  seedTest r false && seedTest r true &&
    (x.tail == bump (bump (coeff (r-1) false))) &&
    (x.tail == y.tail) && (2 * headN x == 2 * headN y + delta r) &&
    decide (0 < delta r) && decide (nearCol r < start r)

theorem bridges : (List.range 12).all (fun i => bridgeTest (6+i)) = true := by native_decide
theorem five_check : coeff 5 false = [1] := by decide +kernel

theorem usable {r : Nat} (a : 6 ≤ r) (b : r ≤ 17) :
    seedTest r false = true ∧ seedTest r true = true ∧
    (coeff r false).tail = bump (bump (coeff (r-1) false)) ∧
    (coeff r false).tail = (coeff r true).tail ∧
    2 * headN (coeff r false) = 2 * headN (coeff r true) + delta r ∧
    0 < delta r ∧ nearCol r < start r := by
  have h := List.all_eq_true.mp bridges (r-6) (List.mem_range.mpr (by omega))
  change bridgeTest (6+(r-6)) = true at h
  rw [show 6+(r-6)=r by omega] at h
  simp only [bridgeTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  exact h

theorem seeded {r : Nat} (a : 6 ≤ r) (b : r ≤ 17) (s : Bool) :
    chain r (ladder r s) = true ∧
    test r (pattern r s) (fun p => p == headP (ladder r s)) 0 (start r) root = true := by
  have h := usable a b
  cases s
  · simpa only [seedTest,Bool.and_eq_true] using h.1
  · simpa only [seedTest,Bool.and_eq_true] using h.2.1

theorem long_eval {r t : Nat} (a : 6 ≤ r) (b : r ≤ 17) (bound : start r ≤ t)
    (s : Bool) (c : Mask) :
    payoff r root (emit (pattern r s) c 0 t) = series (coeff r s) (t-start r) := by
  obtain ⟨e,g⟩ := seeded a b s
  have h := (usable a b).2.2.2.2.2.2
  rw [show t = start r + (t-start r) by omega,emit_split,Nat.zero_add,
      after r s _ _ c h]
  obtain ⟨p,eq,f⟩ := test_ok c (emit (fun _ => plain) c (start r) (t-start r)) g
  have ep : p = headP (ladder r s) := eq_of_beq eq
  rw [f,ep,chain_ok _ _ _ _ _ e,show start r + (t-start r) - start r = t-start r by omega]
  rfl

theorem pascal {r t : Nat} (a : 6 ≤ r) (b : r ≤ 17) (bound : start r ≤ t) :
    M r (t+1) = M r t + M (r-1) t := by
  have h := (usable a b).2.2.1
  have sub : t+1-start r = t-start r + 1 := by omega
  have sub' : t-start (r-1) = t-start r + 1 + 1 := by unfold start at *; omega
  unfold M
  rw [sub,series,h,bump_ok,bump_ok,sub',Nat.mul_add]

theorem fifth (t : Nat) : M 5 t = 2 := by
  unfold M
  rw [five_check]
  generalize t - start 5 = n
  induction n with
  | zero => rfl
  | succ n ih => rw [series,show [1].tail = ([] : List Nat) by rfl,series_nil,Nat.add_zero]; exact ih

theorem gap_series {r : Nat} (a : 6 ≤ r) (b : r ≤ 17) (n : Nat) :
    2 * series (coeff r true) n + delta r = 2 * series (coeff r false) n := by
  have h := (usable a b).2.2.2
  induction n with
  | zero => exact h.2.1.symm
  | succ n ih => rw [series,series.eq_2 (coeff r false),h.1]; omega

#print axioms pascal
#print axioms long_eval
end SAIL.Lawrence.Finite.Long
