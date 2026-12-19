/- Optional evaluator for kernel-only proofs, independent of hash tables. -/
import Statement
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Kernel
abbrev Fn := Five → Nat
abbrev Row := Five × Nat
inductive Tree where
  | leaf (z : Five) (v : Nat)
  | fork (cut : Nat) (l r : Tree)
def index (z : Five) : Nat := (((z.a*8+z.b)*8+z.c)*8+z.d)*8+z.e

def lookup (z : Five) (otherwise : Five → Nat) : Tree → Nat
  | .leaf y v => if z == y then v else otherwise z
  | .fork cut l r => if index z < cut then lookup z otherwise l else lookup z otherwise r

def every (f : Row → Bool) : Tree → Bool
  | .leaf y v => f (y,v)
  | .fork _ l r => every f l && every f r

theorem lookup_eq (V : Fn) (m : Tree) (z : Five)
    (good : every (fun a => V a.1 == a.2) m = true) : lookup z V m = V z := by
  induction m with
  | leaf y v =>
    simp only [every,beq_iff_eq] at good
    rw [lookup]; split
    next e => have h : z = y := eq_of_beq e
              rw [h,good]
    next => rfl
  | fork cut l r el er =>
    rw [every,Bool.and_eq_true] at good
    rw [lookup]; split
    · exact el good.1
    · exact er good.2

def readRow (r u : Nat) (m : Tree) (z : Five) : Nat :=
  if fiveFlag z r = 0 then 0 else lookup z (cap r u) m
def recompute (r u : Nat) (v : Fn) (z : Five) : Nat :=
  if fiveFlag z r = 0 then 0 else
  best (fun h => v (advanceZ r u z h false) + v (advanceZ r u z h true)) (assignments (rows z))

theorem check_row (r u : Nat) (v : Fn) (prev : v = cap r u) (m : Tree)
    (e : every (fun a => recompute r u v a.1 == a.2) m = true) :
    readRow r (u+1) m = cap r (u+1) := by
  have eq : recompute r u v = cap r (u+1) := by
    funext z; rw [prev,recompute,cap.eq_2]
  rw [eq] at e
  funext z
  rw [readRow]
  split
  next d => exact (cap_dead _ _ _ d).symm
  next => exact lookup_eq _ _ _ e

end SAIL.Lawrence.Finite.Kernel
