/- All legal columns, without quotienting by any relabeling. -/
import Core
set_option autoImplicit false
namespace SAIL.Lawrence.Finite

structure Case where
  r : Nat
  t : Nat
  high : Nat
  low : Nat
  deriving Repr, DecidableEq

def lo (c : Case) (j : Nat) := c.r + j - c.t
def hi (c : Case) (j : Nat) := min j (c.r - 1)
def width (c : Case) (j : Nat) := hi c j - lo c j
def band (c : Case) (j : Nat) (h : Gap) : Prop :=
  ∀ i, (i ≤ lo c j ∨ hi c j < i) → h i = false
def cols (c : Case) (j : Nat) : List Gap :=
  (List.range (2 ^ width c j)).map (fun k i => (k <<< (lo c j+1)).testBit i)

theorem represent (k : Nat) (f : Gap) : ∃ n : Nat, n < 2^k ∧
    ∀ i, i < k → n.testBit i = f i := by
  induction k generalizing f with
  | zero => exact ⟨0,by decide,by intro i hi; omega⟩
  | succ k ih =>
    obtain ⟨n,hn,e⟩ := ih (fun i => f (i+1))
    refine ⟨2*n+(f 0).toNat,?_,?_⟩
    · rw [Nat.pow_succ]; cases f 0 <;> simp <;> omega
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.testBit_zero]
        cases f 0 <;> simp
      | succ i =>
        rw [Nat.testBit_succ,show (2*n+(f 0).toNat)/2 = n by cases f 0 <;> simp <;> omega]
        exact e i (by omega)

theorem complete_cols (c : Case) (j : Nat) (h : Gap) : h ∈ cols c j ↔ band c j h := by
  simp only [cols,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨n,hn,rfl⟩ i hi'
    dsimp only
    rw [Nat.testBit_shiftLeft]
    by_cases small : i ≤ lo c j
    · simp [show ¬ i ≥ lo c j+1 by omega]
    · have w : width c j ≤ i - (lo c j+1) := by unfold width; omega
      have e := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) w))
      simp [e]
  · intro hb
    obtain ⟨n,hn,e⟩ := represent (width c j) (fun x => h (lo c j+1+x))
    refine ⟨n,hn,?_⟩
    funext i
    rw [Nat.testBit_shiftLeft]
    by_cases small : i ≤ lo c j
    · simp [show ¬ i ≥ lo c j+1 by omega,hb i (.inl small)]
    · by_cases big : hi c j < i
      · have w : width c j ≤ i - (lo c j+1) := by unfold width; omega
        have v := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) w))
        simp [v,hb i (.inr big)]
      · rw [e _ (by unfold width; omega),show lo c j+1+(i-(lo c j+1)) = i by omega]
        simp [show i ≥ lo c j+1 by omega]

theorem unique_cols (c : Case) (j : Nat) : (cols c j).Nodup := by
  unfold cols List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro a b h eq
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrFun eq (i+(lo c j+1))
  simpa [Nat.testBit_shiftLeft] using e

theorem num_cols (c : Case) (j : Nat) : (cols c j).length = 2^width c j := by
  simp [cols]

/-- A column is read at its actual board cells, by adjacent XOR. -/
def cells (h : Gap) (i : Nat) := h i ^^ h (i+1)

theorem unique_bits (c : Case) (j : Nat) (h g : Gap)
    (a : h ∈ cols c j) (b : g ∈ cols c j)
    (e : ∀ i, lo c j ≤ i → i < hi c j → cells h i = cells g i) : h = g := by
  have u := (complete_cols c j h).mp a
  have v := (complete_cols c j g).mp b
  funext i
  induction i with
  | zero => rw [u 0 (by omega),v 0 (by omega)]
  | succ i ih =>
    by_cases inside : lo c j ≤ i ∧ i < hi c j
    · have eq := e i inside.1 inside.2
      unfold cells at eq
      rw [ih] at eq
      simpa using eq
    · rw [u _ (by omega),v _ (by omega)]

/-- Independently realize every desired active board bit. -/
def encode (c : Case) (j : Nat) (B : Gap) : Gap :=
  fun i => if lo c j < i ∧ i ≤ hi c j then integrate (fun k =>
                      if k < lo c j then false else B k) i else false

theorem encode_col (c : Case) (j : Nat) (B : Gap) : encode c j B ∈ cols c j := by
  rw [complete_cols]
  intro i h
  simp [encode,show ¬ (lo c j < i ∧ i ≤ hi c j) by omega]

theorem encode_cells (c : Case) (j : Nat) (B : Gap) (i : Nat)
    (a : lo c j ≤ i) (b : i < hi c j) : cells (encode c j B) i = B i := by
  let v := fun k => if k < lo c j then false else B k
  have aux (l : Nat) (hl : l ≤ lo c j) : integrate v l = false := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [integrate,ih (by omega)]
      simp [v,show l < lo c j by omega]
  have e (k : Nat) (hk : k ≤ hi c j) : encode c j B k = integrate v k := by
    by_cases low : k ≤ lo c j
    · rw [aux k low]
      simp [encode,show ¬lo c j < k by omega]
    · simp [encode,v,show lo c j < k by omega,hk]
  rw [cells,e _ (by omega),e _ (by omega)]
  change diff (integrate v) i = _
  rw [diff_integrate]
  simp [v,show ¬ i < lo c j by omega]

def left (c : Case) : Nat × Nat := if c.r = 6 then (2,3) else (0,c.t-c.r)
def right (c : Case) : Nat × Nat := if c.r = 6 then (2,c.t-4) else (c.r-2,c.r-1)

inductive Kind where
  | flat | first | second | other
  deriving DecidableEq, Hashable, Repr

def combine (a b : Kind) : Kind :=
  match a,b with
  | .flat,k => k
  | k,.flat => k
  | _,_ => .other

def constant (c : Case) (j : Nat) (B : Gap) : Bool :=
  let l := lo c j
  (List.range (width c j)).all fun k => B (l+k) == B l

def exceptAt (c : Case) (j : Nat) (B : Gap) (p : Nat × Nat) : Bool :=
  p.2 == j && decide (lo c j ≤ p.1 ∧ p.1 < hi c j) &&
    constant c j (fun i => B i ^^ (i == p.1))

def mark (c : Case) (j : Nat) (B : Gap) : Kind :=
  if constant c j B then .flat else
  if exceptAt c j B (left c) then .first else
  if exceptAt c j B (right c) then .second else .other

theorem constant_iff (c : Case) (j : Nat) (B : Gap) : constant c j B = true ↔
    ∀ i, lo c j ≤ i → i < hi c j → B i = B (lo c j) := by
  simp only [constant,List.all_eq_true,List.mem_range,beq_iff_eq,width]
  constructor
  · intro h i a b
    simpa [Nat.add_sub_of_le a] using h (i-lo c j) (by omega)
  · intro h k hk; exact h _ (by omega) (by omega)

theorem mark_eq (c : Case) (j : Nat) (B D : Gap)
    (e : ∀ i, lo c j ≤ i → i < hi c j → B i = D i) :
    mark c j B = mark c j D := by
  have same (m : Gap) :
      constant c j (fun i => B i ^^ m i) = constant c j (fun i => D i ^^ m i) := by
    apply Bool.eq_iff_iff.mpr
    rw [constant_iff,constant_iff]
    constructor <;> intro h i a b <;>
      simpa only [e i a b,e _ (Nat.le_refl _) (by omega)] using h i a b
  have flat : constant c j B = constant c j D := by simpa using same (fun _ => false)
  simp only [mark,exceptAt,flat,same]

end SAIL.Lawrence.Finite
