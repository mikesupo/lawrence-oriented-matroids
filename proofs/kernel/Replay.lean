/- For the rank-six base cases we can remove the native evaluator entirely.
   Each finite table is just a hint. Missing keys fall back to the specification. -/
import Fast
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Kernel

variable (r : Nat) (bounds : Nat → Fn)

def addZ (u : Nat) (z : Five) (m : Nat) (p : Profile) :=
  if bounds u z = 0 then p else join z m p

def push (u : Nat) (h : Gap) : Profile → Profile → Profile
  | [],a => a
  | (z,m)::p,a =>
    let a' := addZ bounds u (advanceZ r u z h false) m a
    push u h p (addZ bounds u (advanceZ r u z h true) m a')

theorem push_correct (exact_bounds : ∀ t, bounds t = cap r t) (u : Nat) (h : Gap) (p a : Profile) (m : CM r) :
    push r bounds u h p a = expand m u h p a := by
  induction p generalizing a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨z,k⟩ := x
    rw [push,expand,ih]
    simp only [addZ,keep,access_eq,exact_bounds]

abbrev Layer := Kind → Profile → Report
abbrev Entry := Kind × Profile × Report

def tier (c : Case) (u : Nat) (table : List Entry) : Layer := fun k p =>
  match table.find? (fun e => k == e.1 && p == e.2.1) with
  | some e => e.2.2
  | none => reference c u k p

theorem tier_eq (c : Case) (u : Nat) (table : List Entry)
    (checked : table.all (fun e => decide (reference c u e.1 e.2.1 = e.2.2)) = true) :
    tier c u table = reference c u := by
  funext k p
  unfold tier
  split
  next e he =>
    have eq := of_decide_eq_true (List.all_eq_true.mp checked e (List.mem_of_find?_eq_some he))
    have h := List.find?_some he
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,h.2,eq]
  next => rfl

theorem low_other (c : Case) (u : Nat) (p : Profile)
    (h : total (cap c.r u) p < c.low) : reference c u .other p = zero := by
  unfold reference
  apply Eq.trans _ (walk_zero c u)
  apply walk_congr
  intro hs len
  have e : total (value c.r hs) p ≤ total (cap c.r u) p := by
    clear h
    induction p with
    | nil => exact Nat.le_refl _
    | cons x p ih =>
      rw [total,total]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by rw [← len]; exact cap_valid _ _ _)) ih
  rw [other_stays]
  simp [grade,zero,show total (value c.r hs) p < c.low by omega]

def evalLayer (c : Case) (u : Nat) (prev : Layer) : Layer := fun k p =>
  let j := c.t-(u+1)
  collect (fun h =>
    let kind := combine k (mark c j (cells h))
    let q := push r bounds u h p []
    if kind = .other ∧ total (bounds u) q < c.low then zero else prev kind q) (cols c j)

theorem eval_correct (c : Case) (u : Nat) (pr : Layer)
    (s : c.r = r) (exact_bounds : ∀ t, bounds t = cap r t) (hu : u+1 ≤ c.t) (hpr : pr = reference c u) :
    evalLayer r bounds c u pr = reference c (u+1) := by
  funext k p
  unfold evalLayer
  rw [reference,walk]
  dsimp only
  apply collect_congr
  intro h _
  let m : CM c.r := Std.DHashMap.emptyWithCapacity 8
  have a : push r bounds u h p [] = expand m u h p [] := by
    revert m
    generalize c.r = r' at s
    subst r'
    exact push_correct r bounds exact_bounds _ _ _ _ _
  rw [ref_step c u hu k p m h,← a,hpr,exact_bounds,← s]
  split
  next e => rw [e.1]; exact (low_other _ _ _ e.2).symm
  next => rfl

theorem checked_tier (c : Case) (u : Nat) (pr : Layer) (tab : List Entry)
    (s : c.r = r) (exact_bounds : ∀ t, bounds t = cap r t) (hu : u+1 ≤ c.t) (hpr : pr = reference c u)
    (ok : tab.all (fun e => decide (evalLayer r bounds c u pr e.1 e.2.1 = e.2.2)) = true) :
    tier c (u+1) tab = reference c (u+1) := by
  rw [eval_correct r bounds c u pr s exact_bounds hu hpr] at ok
  exact tier_eq c (u+1) tab ok

theorem checked_root (c : Case) (pr : Layer) (h : pr = reference c c.t)
    (ok : 0 < c.low ∧ c.low < c.high ∧ 2*c.low + delta c.r = 2*c.high ∧
            pr .flat root = target c) : Verified c := by
  rw [h,ref_root] at ok
  exact ok
end SAIL.Lawrence.Finite.Kernel
