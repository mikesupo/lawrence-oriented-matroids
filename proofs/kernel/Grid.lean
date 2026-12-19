/- The grid is generated from its mathematical bounds. No table is read. -/
import Search
set_option autoImplicit false
namespace SAIL.Lawrence.Finite

def bin (a : Nat) : Nat → Nat
  | 0 => 1
  | b+1 => (bin a b * (a-b)) / (b+1)

/-- The alternating half-count in the manuscript, including the correction.
    All subtracted top indices have positive lower indices on this grid. -/
def alt (r n : Nat) :=
  let d := n+1-r
  let u := r-3
  ((List.range (r-4)).map (bin (n-1))).foldl Nat.add 0 +
  bin (n-2*d) d + 2*bin (n-2*d-1) (d-1) +
  bin u (d+2) + bin (u-1) (d+1) + n*bin u d

def delta (r : Nat) := if r = 6 then 4 else (r-3)*(r-4)

def mk (r n : Nat) : Case :=
  let m := alt r n
  ⟨r,n-1,m,m - delta r / 2⟩

def inScope (r n : Nat) : Prop :=
  6 ≤ r ∧ r ≤ 17 ∧ r+3 ≤ n ∧ (n+3 ≤ 2*r ∨ (r ≤ 7 ∧ n+2 = 2*r))

def grid := (List.range 12).flatMap (fun i =>
  let r := i+6
  (List.range (i+1+(if i ≤ 1 then 1 else 0))).map (fun j => (r,r+3+j)))

theorem grid_spec (r n : Nat) : (r,n) ∈ grid ↔ inScope r n := by
  simp only [grid,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,inScope]
  constructor
  · rintro ⟨i,hi,j,hj,e,a⟩; split at hj <;> omega
  · intro h
    refine ⟨r-6,by omega,n-(r+3),?_,by omega,by omega⟩
    split <;> omega

theorem grid_size : grid.length = 80 := by decide +kernel

def checkOne (p : Nat × Nat) : Bool :=
  let c := mk p.1 p.2
  decide (0 < c.low ∧ c.low < c.high ∧ 2*c.low + delta c.r = 2*c.high ∧
          (certified c).val = target c)

def sweep := grid.all checkOne

def Verified (c : Case) : Prop :=
  0 < c.low ∧ c.low < c.high ∧ 2*c.low + delta c.r = 2*c.high ∧ census c = target c

theorem sweep_sound (ok : sweep = true) (r n : Nat) (bounds : inScope r n) :
    Verified (mk r n) := by
  have e := List.all_eq_true.mp ok (r,n) ((grid_spec r n).mpr bounds)
  unfold checkOne at e
  have v := of_decide_eq_true e
  exact ⟨v.1,v.2.1,v.2.2.1,(certified _).property.symm.trans v.2.2.2⟩

end SAIL.Lawrence.Finite
