/- Induction supplement • Michael S. Moniz • S.A.I.L.
   Linear propagation of the five-state profiles. -/
import KernelCorollary
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

abbrev Tape := Nat → Bool → Gap
def plain (b : Bool) : Gap := fun i => parity i && b
def stripe (i : Nat) (b : Bool) : Gap := fun l => plain b l ^^ decide (i < l)
def nearRow (r : Nat) := if r = 6 then 2 else r-2
def nearCol (r : Nat) := if r = 6 then 3 else r-1
def pattern (r : Nat) (active : Bool) : Tape := fun j =>
  if active && j == nearCol r then stripe (nearRow r) else plain

def emit (H : Tape) (b : Mask) (j : Nat) : Nat → List Gap
  | 0 => []
  | n+1 => H j (b j) :: emit H b (j+1) n

theorem emit_split (H : Tape) (b : Mask) (j m n : Nat) :
    emit H b j (m+n) = emit H b j m ++ emit H b (j+m) n := by
  induction m generalizing j with
  | zero => simp [emit]
  | succ m ih =>
    rw [Nat.succ_add,emit,emit,ih,List.cons_append,show j+1+m=j+(m+1) by omega]

def payoff (r : Nat) (p : Profile) (l : List Gap) := total (value r l) p
def mass (r : Nat) (p : Profile) := payoff r p []
def putLive (r : Nat) (z : Five) (m : Nat) (a : Profile) :=
  if fiveFlag z r = 0 then a else join z m a

def flow (r : Nat) (h : Gap) : Profile → Profile
  | [] => []
  | (z,m)::p => putLive r (child z h true) m (putLive r (child z h false) m (flow r h p))

theorem live_eq (r : Nat) (l : List Gap) (z : Five) (m : Nat) (a : Profile) :
    total (value r l) (putLive r z m a) = m * value r l z + total (value r l) a := by
  unfold putLive
  split
  next e => simp [lost r l z e]
  next => exact total_join _ _ _ _

theorem flow_eq (r : Nat) (l : List Gap) (h : Gap) (p : Profile) :
    payoff r p (h::l) = payoff r (flow r h p) l := by
  unfold payoff
  induction p with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨z,m⟩ := x
    rw [flow,live_eq,live_eq,total,ih,value,Nat.mul_add]
    omega

def merge : Profile → Profile → Profile
  | [],p => p
  | (z,m)::l,p => join z m (merge l p)

theorem merge_eq (r : Nat) (l : List Gap) (p q : Profile) :
    payoff r (merge p q) l = payoff r p l + payoff r q l := by
  unfold payoff
  induction p with
  | nil => simp [merge,total]
  | cons x p ih =>
    obtain ⟨z,m⟩ := x
    rw [merge,total_join,total,ih,Nat.add_assoc]

/-- Universal test over the colors of a finite piece. Identical children need one check. -/
def test (r : Nat) (H : Tape) (endTest : Profile → Bool) : Nat → Nat → Profile → Bool
  | _,0,p => endTest p
  | j,n+1,p =>
    let a := flow r (H j false) p
    let b := flow r (H j true) p
    test r H endTest (j+1) n a && (a == b || test r H endTest (j+1) n b)

theorem test_ok {r : Nat} {H : Tape} {f : Profile → Bool} (b : Mask) (l : List Gap)
    {j n : Nat} {p : Profile} (e : test r H f j n p = true) :
    ∃ q, f q = true ∧ payoff r p (emit H b j n ++ l) = payoff r q l := by
  induction n generalizing j p with
  | zero => exact ⟨p,e,rfl⟩
  | succ n ih =>
    rw [emit,List.cons_append,flow_eq]
    apply ih
    simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at e
    cases b j
    · exact e.1
    · rcases e.2 with eq|ok
      · rw [← eq]; exact e.1
      · exact ok

def headP (L : List Profile) : Profile := L.headD []
def headN (L : List Nat) : Nat := L.headD 0
def co (r : Nat) (l : List Gap) (L : List Profile) := L.map (fun p => payoff r p l)
def coefficients (r : Nat) (L : List Profile) := co r [] L

def chain (r : Nat) : List Profile → Bool
  | [] => true
  | p::ps =>
    let w := merge p (headP ps)
    (flow r (plain false) p == w) && (flow r (plain true) p == w) && chain r ps

/-- Entries of a list are initial forward differences. -/
def series (xs : List Nat) : Nat → Nat
  | 0 => headN xs
  | m+1 => series xs m + series xs.tail m

theorem series_nil (m : Nat) : series [] m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [series,ih]

theorem chain_eval (l : List Gap) (r : Nat) (n : Nat) (b : Mask) (j : Nat) (L : List Profile)
    (e : chain r L = true) :
    payoff r (headP L) (emit (fun _ => plain) b j n ++ l) = series (co r l L) n := by
  induction n generalizing L j with
  | zero => cases L <;> rfl
  | succ n ih =>
    cases L with
    | nil => rw [show co r l [] = [] by rfl,series_nil]; rfl
    | cons p ps =>
      simp only [chain,Bool.and_eq_true,beq_iff_eq] at e
      have h : flow r (plain (b j)) p = merge p (headP ps) := by
        cases b j
        · exact e.1.1
        · exact e.1.2
      have orig : chain r (p::ps) = true := by simp only [chain,Bool.and_eq_true,beq_iff_eq]; exact e
      rw [emit,List.cons_append,flow_eq,show headP (p::ps) = p by rfl,h,merge_eq,series]
      have a := ih (j+1) (p::ps) orig
      change payoff r p _ = _ at a
      rw [a, ih (j+1) ps e.2]; rfl

theorem chain_ok (r : Nat) (n : Nat) (b : Mask) (j : Nat) (L : List Profile)
    (e : chain r L = true) :
    payoff r (headP L) (emit (fun _ => plain) b j n) = series (coefficients r L) n := by
  simpa [coefficients] using chain_eval [] r n b j L e

def bump : List Nat → List Nat
  | [] => []
  | x::xs => (x + headN xs)::bump xs

theorem bump_ok (xs : List Nat) (m : Nat) : series (bump xs) m = series xs (m+1) := by
  induction m generalizing xs with
  | zero => cases xs <;> rfl
  | succ m ih =>
    rw [series,series.eq_2 xs (m+1),ih,show (bump xs).tail = bump xs.tail by cases xs <;> rfl,ih]

theorem series_gap (xs ys : List Nat) (m : Nat) (d : Nat)
    (e : headN xs = headN ys + d) (h : xs.tail = ys.tail) :
    series xs m = series ys m + d := by
  induction m with
  | zero => exact e
  | succ m ih => rw [series,series.eq_2 ys,ih,h]; omega

theorem after (r : Nat) (a : Bool) (j n : Nat) (b : Mask) (hj : nearCol r < j) :
    emit (pattern r a) b j n = emit (fun _ => plain) b j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [emit,emit,ih (j+1) (by omega)]
    simp [pattern,show j ≠ nearCol r by omega]

end SAIL.Lawrence.Finite.Long
