/-
S.A.I.L. Research • Michael S. Moniz
Lawrence oriented matroids • Common foundation
Proof development by ChatGPT (Astra), after a review by Claude.
Checked with Lean 4.19.0. Requires only the bundled standard library.
Run  lean -t 0 -s 65536 SAIL_Roudneff_Foundation_v0_1.lean
All theorem names are audited at the end of this file.

Reference model: R. Hernández-Ortiz and L. P. Montejano,
New results on k-Roudneff’s conjecture, arXiv:2509.20255v2,
section 2.1, equation (3), Remark 2.2 and Lemma 2.3.
This code starts at the signed maximal-minor convention. It certifies
the mathematics of the per-board test, not the full extremal search.
-/
import Std
set_option autoImplicit false

-- Foundation
/-
S.A.I.L. Research | Michael S. Moniz | 18 December 2026
Lawrence oriented matroids, signed-minor foundation.
Boolean true means a negative sign.  All indices are zero based.
Only the initial r rows and t+1 columns are mathematically relevant.
The input model is the Lawrence signed-minor formula, not an axiom system
for arbitrary oriented matroids. See the scope note in README.md.
-/



namespace SAIL.Lawrence
abbrev Matrix := Nat → Nat → Bool
abbrev Mask := Nat → Bool
abbrev Labels := Nat → Nat

def weight (f : Mask) : Nat → Nat
  | 0 => 0
  | n+1 => weight f n + (f n).toNat

def productBit (v : Mask) : Nat → Bool
  | 0 => false
  | n+1 => productBit v n ^^ v n

def parity : Nat → Bool
  | 0 => false
  | i+1 => !(parity i)

/-- The ith sign of the alternating list of deleted maximal minors.
    The selected column in row j skips support position i. -/
def minor (A : Matrix) (x : Labels) (r i : Nat) : Bool :=
  productBit (fun j => A j (x (if j < i then j else j+1))) r

def sign (A : Matrix) (x : Labels) (r i : Nat) : Bool :=
  parity i ^^ minor A x r i

def Support (x : Labels) (r t : Nat) : Prop :=
  (∀ i, i < r → x i < x (i+1)) ∧ x r ≤ t

def twist (A : Matrix) (f : Mask) : Matrix := fun i j => A i j ^^ f j

/-- There are at least k+1 of each sign in every circuit. -/
def Neighborly (A : Matrix) (r t k : Nat) : Prop :=
  ∀ x, Support x r t → ∀ b : Bool,
    k < weight (fun i => sign A x r i ^^ b) (r+1)

theorem prod_congr (f g : Mask) (n : Nat) (e : ∀ i, i < n → f i = g i) :
    productBit f n = productBit g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [productBit, productBit, ih (fun i h => e i (by omega)), e n (by omega)]

theorem prod_one (f g : Mask) (n i : Nat) (hi : i < n)
    (e : ∀ j, j < n → j ≠ i → f j = g j) :
    (productBit f n ^^ productBit g n) = (f i ^^ g i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [productBit, productBit]
    by_cases h : i = n
    · subst i
      rw [prod_congr f g n (fun j hj => e j (by omega) (by omega))]
      generalize productBit g n = a; generalize f n = b; generalize g n = c
      cases a <;> cases b <;> cases c <;> rfl
    · rw [e n (by omega) (Ne.symm h), ← ih (by omega) (fun j hj => e j (by omega))]
      generalize productBit f n = a; generalize productBit g n = b; generalize g n = c
      cases a <;> cases b <;> cases c <;> rfl

/-- Adjacent deleted minors differ in exactly one row factor. -/
theorem adjacent (A : Matrix) (x : Labels) (r i : Nat) (hi : i < r) :
    (sign A x r i ^^ sign A x r (i+1)) = !(A i (x i) ^^ A i (x (i+1))) := by
  have h : (minor A x r i ^^ minor A x r (i+1)) =
      (A i (x (i+1)) ^^ A i (x i)) := by
    unfold minor
    rw [prod_one _ _ r i hi]
    · simp
    · intro j _ hj
      by_cases l : j < i
      · simp [l, show j < i + 1 by omega]
      · simp [l, show ¬ j < i + 1 by omega]
  unfold sign
  rw [parity]
  generalize parity i = p
  generalize minor A x r i = a at *
  generalize minor A x r (i+1) = b at *
  generalize A i (x i) = u at *
  generalize A i (x (i+1)) = v at *
  cases p <;> cases a <;> cases b <;> cases u <;> cases v <;> simp_all

def Crosses (A : Matrix) (x : Labels) (r : Nat) : Prop :=
  ∀ i, i < r → A i (x i) ≠ A i (x (i+1))

theorem xor_step (p q a b u v : Bool) (h : (p ^^ q) = !(a ^^ b)) :
    ((p ^^ u) = (q ^^ v)) ↔ ((a ^^ u) ≠ (b ^^ v)) := by
  revert h
  decide +revert

/-- A constant circuit sign after multiplying by the selected flags is
    equivalent to changes in all successive rows of the twisted matrix. -/
theorem cross_iff (A : Matrix) (x : Labels) (r : Nat) (f : Mask) :
    Crosses (twist A f) x r ↔
    ∃ b : Bool, ∀ i, i ≤ r → (sign A x r i ^^ f (x i)) = b := by
  have adj (i : Nat) (hi : i < r) :=
    xor_step _ _ _ _ (f (x i)) (f (x (i+1))) (adjacent A x r i hi)
  constructor
  · intro h
    refine ⟨sign A x r 0 ^^ f (x 0), ?_⟩
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => exact ((adj i hi).mpr (h i hi)).symm.trans (ih (by omega))
  · rintro ⟨b,h⟩ i hi
    exact (adj i hi).mp ((h i (by omega)).trans (h (i+1) hi).symm)

def scan (A : Matrix) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let m := scan A t
    if A m t = A m (t+1) then m else m+1

theorem scan_step (A : Matrix) (t : Nat) : scan A t ≤ scan A (t+1) := by
  rw [scan]; split <;> omega

theorem scan_mono (A : Matrix) {u v : Nat} (hu : u ≤ v) : scan A u ≤ scan A v := by
  induction v with
  | zero => have : u = 0 := by omega
            subst u; exact Nat.le_refl _
  | succ v ih =>
    by_cases h : u = v+1
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (scan_step A v)

theorem same_row (A : Matrix) (i u v : Nat) (h : u ≤ v)
    (a : scan A u = i) (b : scan A v = i) : A i u = A i v := by
  induction v with
  | zero => have : u = 0 := by omega
            rw [this]
  | succ v ih =>
    by_cases h' : u = v+1
    · rw [h']
    have huv : u ≤ v := by omega
    have e : scan A v = i := by
      have := scan_mono A huv
      have := scan_step A v
      omega
    rw [scan] at b
    simp only [e] at b
    split at b
    · exact (ih huv e).trans (by assumption)
    · omega

theorem label_le (x : Labels) {r a b : Nat} (h : ∀ i, i < r → x i < x (i+1))
    (ha : a ≤ b) (hb : b ≤ r) : x a ≤ x b := by
  induction b with
  | zero => have ha' : a = 0 := by omega
            simp [ha']
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (h b hb))

/-- The greedy scan has reached each required row by its witness endpoint. -/
theorem witness_bound (A : Matrix) (x : Labels) (r t : Nat)
    (s : Support x r t) (h : Crosses A x r) : r ≤ scan A t := by
  have aux : ∀ i, i ≤ r → i ≤ scan A (x i) := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have u := ih (by omega)
      have v := s.1 i hi
      have w := scan_mono A (Nat.le_of_lt v)
      by_cases e : i+1 ≤ scan A (x (i+1))
      · exact e
      exact False.elim (h i hi (same_row A i _ _ (Nat.le_of_lt v) (by omega) (by omega)))
  exact Nat.le_trans (aux r (Nat.le_refl _)) (scan_mono A s.2)

/-- Conversely, return all chosen endpoints and the sign at the unfinished row. -/
theorem scan_witness (A : Matrix) (t : Nat) :
    ∃ x, Support x (scan A t) t ∧ Crosses A x (scan A t) ∧
      A (scan A t) (x (scan A t)) = A (scan A t) t := by
  induction t with
  | zero => exact ⟨fun _ => 0, ⟨by simp [scan],Nat.le_refl _⟩,by simp [Crosses,scan],rfl⟩
  | succ t ih =>
    obtain ⟨x,s,c,e⟩ := ih
    rw [scan]
    split
    next he => exact ⟨x,⟨s.1,Nat.le.step s.2⟩,c,e.trans he⟩
    next he =>
      let y : Labels := fun i => if i = scan A t + 1 then t+1 else x i
      have old (i : Nat) (hi : i ≤ scan A t) : y i = x i := by
        simp [y, show i ≠ scan A t + 1 by omega]
      have last : y (scan A t + 1) = t+1 := by simp [y]
      refine ⟨y,⟨?_,by simp [last]⟩,?_,by rw [last]⟩
      · intro i hi
        rw [old i (by omega)]
        by_cases hi' : i = scan A t
        · subst i; rw [last]; exact Nat.lt_succ_of_le s.2
        rw [old (i+1) (by omega)]
        exact s.1 i (by omega)
      · intro i hi
        rw [old i (by omega)]
        by_cases hi' : i = scan A t
        · subst i; rw [last,e]; exact he
        rw [old (i+1) (by omega)]
        exact c i (by omega)

theorem scan_iff (A : Matrix) (r t : Nat) :
    r ≤ scan A t ↔ ∃ x, Support x r t ∧ Crosses A x r := by
  constructor
  · intro h
    obtain ⟨x,s,c,_⟩ := scan_witness A t
    exact ⟨x,⟨fun i hi => s.1 i (by omega),
      Nat.le_trans (label_le x s.1 h (Nat.le_refl _)) s.2⟩,fun i hi => c i (by omega)⟩
  · rintro ⟨x,s,c⟩
    exact witness_bound A x r t s c

theorem greedy_circuit (A : Matrix) (r t : Nat) (f : Mask) :
    r ≤ scan (twist A f) t ↔
    ∃ x, Support x r t ∧ ∃ b : Bool, ∀ i, i ≤ r → (sign A x r i ^^ f (x i)) = b := by
  simp only [scan_iff, cross_iff]

theorem weight_mono (f : Mask) {i j : Nat} (h : i ≤ j) : weight f i ≤ weight f j := by
  induction j with
  | zero => have e : i = 0 := by omega
            simp [e]
  | succ j ih =>
    by_cases e : i = j+1
    · simp [e]
    rw [weight.eq_2 f j]
    have := ih (by omega)
    omega

theorem weight_congr (f g : Mask) (n : Nat) (e : ∀ i, i < n → f i = g i) :
    weight f n = weight g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [weight, weight, ih (fun i hi => e i (by omega)), e n (by omega)]

theorem weight_tail (f : Mask) {i j : Nat} (h : i ≤ j) (z : ∀ l, i ≤ l → f l = false) :
    weight f j = weight f i := by
  induction j with
  | zero => have e : i = 0 := by omega
            simp [e]
  | succ j ih =>
    by_cases e : i = j+1
    · simp [e]
    simp [weight.eq_2 f j, z j (by omega), ih (by omega)]

/-- Restricting to a strictly increasing support never adds a flip. -/
theorem restrict_cost (x : Labels) (r t : Nat) (s : Support x r t) (f : Mask) :
    weight (fun i => f (x i)) (r+1) ≤ weight f (t+1) := by
  induction r generalizing t with
  | zero =>
    have e := weight_mono f (Nat.succ_le_succ s.2)
    rw [weight.eq_2 f (x 0)] at e
    change 0 + (f (x 0)).toNat ≤ weight f t.succ
    omega
  | succ r ih =>
    have hx := s.1 r (by omega)
    have v := ih (x r) ⟨fun i hi => s.1 i (by omega), Nat.le_refl _⟩
    have w := weight_mono f hx
    have e := weight_mono f (Nat.succ_le_succ s.2)
    change weight f (x r+1) ≤ weight f (x (r+1)) at w
    change weight f (x (r+1)+1) ≤ weight f (t+1) at e
    rw [weight.eq_2 f (x (r+1))] at e
    rw [weight.eq_2 _ (r+1)]
    omega

/-- Extend prescribed support flags by zero outside the selected labels.
    The extension has exactly the cost on the support. -/
theorem extend_flags (x : Labels) (g : Mask) (r : Nat)
    (s : ∀ i, i < r → x i < x (i+1)) :
    ∃ f : Mask, (∀ i, i ≤ r → f (x i) = g i) ∧
      weight f (x r+1) = weight g (r+1) ∧ (∀ l, x r < l → f l = false) := by
  induction r with
  | zero =>
    let f : Mask := fun j => if j = x 0 then g 0 else false
    have h : weight f (x 0) = 0 := by
      rw [weight_congr f (fun _ => false) _ (by
        intro j hj; simp [f,show j ≠ x 0 by omega])]
      exact weight_tail (fun _ => false) (Nat.zero_le _) (by simp)
    refine ⟨f,?_,?_,?_⟩
    · intro i hi; have he : i = 0 := by omega
      simp [he,f]
    · rw [weight, h]; simp [f,weight]
    · intro l hl; simp [f,show l ≠ x 0 by omega]
  | succ r ih =>
    obtain ⟨f,hf,hc,hz⟩ := ih (fun i hi => s i (by omega))
    have e := s r (by omega)
    let u : Mask := fun j => if j = x (r+1) then g (r+1) else f j
    refine ⟨u,?_,?_,?_⟩
    · intro i hi
      by_cases h : i = r+1
      · simp [u,h]
      have l := label_le x s (show i ≤ r by omega) (by omega)
      simp [u,show x i ≠ x (r+1) by omega,hf i (by omega)]
    · have v : weight u (x (r+1)) = weight f (x (r+1)) :=
        weight_congr _ _ _ (by intro i hi; simp [u,show i ≠ x (r+1) by omega])
      rw [weight, v, weight_tail f e hz, hc, weight.eq_2 g (r+1)]
      simp [u]
    · intro l hl; simp [u,show l ≠ x (r+1) by omega,hz l (by omega)]

theorem solve_flip (a b c : Bool) : ((a ^^ c) = b) ↔ ((a ^^ b) = c) := by
  decide +revert

/-- Main shared criterion, valid for all ranks and all flip budgets.
    The number of columns is t+1. A matrix inspected here may already
    include the reorientation whose membership is being tested. -/
theorem neighborly_iff (A : Matrix) (r t k : Nat) :
    Neighborly A r t k ↔ ∀ f : Mask, weight f (t+1) ≤ k → scan (twist A f) t < r := by
  constructor
  · intro N f cost
    apply Nat.lt_of_not_ge
    intro hit
    obtain ⟨x,s,b,h⟩ := (greedy_circuit A r t f).mp hit
    have bad := N x s b
    rw [weight_congr _ (fun i => f (x i)) _ (fun i hi => (solve_flip _ _ _).mp (h i (by omega)))] at bad
    have := restrict_cost x r t s f
    omega
  · intro safe x s b
    let g : Mask := fun i => sign A x r i ^^ b
    obtain ⟨f,hf,hc,hz⟩ := extend_flags x g r s.1
    have e := weight_tail f (Nat.succ_le_succ s.2) hz
    apply Nat.lt_of_not_ge
    intro small
    have cost : weight f (t+1) ≤ k := by rw [e,hc]; exact small
    have hit := (greedy_circuit A r t f).mpr
      ⟨x,s,b,fun i hi => (solve_flip _ _ _).mpr (hf i hi).symm⟩
    have := safe f cost
    omega

end SAIL.Lawrence

-- Machines
/-
S.A.I.L. Research | Michael S. Moniz | 18 December 2026
Two exact ways to track the largest reachable greedy row.
All scans here continue past the rejection threshold.  The first time
the threshold is reached is permanent, as proved below.
-/


namespace SAIL.Lawrence

abbrev Gap := Nat → Bool
abbrev Stream := Nat → Gap

def gaps (A : Matrix) : Stream := fun t i => A i t ^^ A i (t+1)
def run (A : Matrix) (t : Nat) (f : Mask) := scan (twist A f) t

def advance (h : Gap) (e d : Bool) (x : Nat) := x + ((h x ^^ e) ^^ d).toNat

theorem advance_mono (h : Gap) (e d : Bool) {x y : Nat} (le : x ≤ y) :
    advance h e d x ≤ advance h e d y := by
  by_cases eq : x = y
  · subst x; exact Nat.le_refl _
  unfold advance
  cases (h x ^^ e ^^ d) <;> simp <;> omega

theorem gap_change (a b e d : Bool) (i : Nat) :
    (if (a ^^ e) = (b ^^ d) then i else i+1) =
    i + (a ^^ b ^^ e ^^ d).toNat := by
  cases a <;> cases b <;> cases e <;> cases d <;> rfl

theorem run_next (A : Matrix) (t : Nat) (f : Mask) :
    run A (t+1) f = advance (gaps A t) (f t) (f (t+1)) (run A t f) := by
  unfold run
  rw [scan]
  exact gap_change _ _ _ _ _

/-- Changing the next endpoint cannot alter the past. -/
theorem run_congr (A : Matrix) (t : Nat) (f g : Mask) (eq : ∀ i, i ≤ t → f i = g i) :
    run A t f = run A t g := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_next, run_next, ih (fun i hi => eq i (by omega)),eq t (by omega),eq (t+1) (by omega)]

def appendFlag (f : Mask) (t : Nat) (d : Bool) : Mask :=
  fun i => if i = t+1 then d else f i

theorem append_old (f : Mask) (t : Nat) (d : Bool) {i : Nat} (hi : i ≤ t) :
    appendFlag f t d i = f i := by simp [appendFlag,show i ≠ t+1 by omega]

theorem append_run (A : Matrix) (t : Nat) (f : Mask) (d : Bool) :
    run A (t+1) (appendFlag f t d) = advance (gaps A t) (f t) d (run A t f) := by
  rw [run_next,run_congr A t _ f (fun i hi => append_old f t d hi),
    append_old f t d (Nat.le_refl _)]
  simp [appendFlag]

theorem append_weight (f : Mask) (t : Nat) (d : Bool) {u : Nat} (hu : u ≤ t+1) :
    weight (appendFlag f t d) u = weight f u :=
  weight_congr _ _ _ (fun _ hi => append_old f t d (by omega))

/-- A certified upper bound with an attaining history. -/
structure Top (A : Matrix) (t : Nat) (P : Mask → Prop) (m : Nat) : Prop where
  upper : ∀ f, P f → run A t f ≤ m
  attain : ∃ f, P f ∧ run A t f = m

/-- Bound earlier flips, excluding the fixed last endpoint. -/
def Fixed (t b : Nat) (e : Bool) (f : Mask) := f t = e ∧ weight f t ≤ b

theorem initial_fixed (A : Matrix) (b : Nat) (e : Bool) : Top A 0 (Fixed 0 b e) 0 :=
  ⟨fun _ _ => Nat.le_refl _,⟨fun _ => e,⟨rfl,Nat.zero_le _⟩,rfl⟩⟩

theorem follow {A : Matrix} {t b m : Nat} {e : Bool}
    (P : Top A t (Fixed t b e) m) (d : Bool) :
    Top A (t+1) (fun f => f (t+1) = d ∧ Fixed t b e f)
      (advance (gaps A t) e d m) := by
  constructor
  · rintro f ⟨hd,h⟩
    rw [run_next,h.1,hd]
    exact advance_mono _ _ _ (P.upper _ h)
  · obtain ⟨f,h,eq⟩ := P.attain
    refine ⟨appendFlag f t d, ⟨by simp [appendFlag],?_,?_⟩,?_⟩
    · exact (append_old f t d (Nat.le_refl _)).trans h.1
    · rw [append_weight _ _ _ (by omega)]; exact h.2
    · rw [append_run, h.1, eq]

theorem fixed_zero {A : Matrix} {t m : Nat} (P : Top A t (Fixed t 0 false) m)
    (d : Bool) : Top A (t+1) (Fixed (t+1) 0 d) (advance (gaps A t) false d m) := by
  have eq : Fixed (t+1) 0 d = fun f => f (t+1) = d ∧ Fixed t 0 false f := by
    funext f
    apply propext
    cases he : f t <;> simp [Fixed,weight,he]
  rw [eq]
  exact follow P d

theorem fixed_more {A : Matrix} {t b u v : Nat}
    (P : Top A t (Fixed t (b+1) false) u) (Q : Top A t (Fixed t b true) v) (d : Bool) :
    Top A (t+1) (Fixed (t+1) (b+1) d)
      (max (advance (gaps A t) false d u) (advance (gaps A t) true d v)) := by
  have p := follow P d
  have q := follow Q d
  constructor
  · rintro f ⟨hd,h⟩
    rw [weight] at h
    cases he : f t with
    | false => exact Nat.le_trans (p.upper f ⟨hd,he,by simp [he] at h; exact h⟩) (Nat.le_max_left _ _)
    | true => exact Nat.le_trans (q.upper f ⟨hd,he,by simp [he] at h; exact h⟩) (Nat.le_max_right _ _)
  · rcases Nat.le_total (advance (gaps A t) false d u) (advance (gaps A t) true d v) with h|h
    · obtain ⟨f,⟨hd,he,cost⟩,eq⟩ := q.attain
      exact ⟨f,⟨hd,by simp [weight,he,cost]⟩,eq.trans (Nat.max_eq_right h).symm⟩
    · obtain ⟨f,⟨hd,he,cost⟩,eq⟩ := p.attain
      exact ⟨f,⟨hd,by simp [weight,he,cost]⟩,eq.trans (Nat.max_eq_left h).symm⟩

structure Five where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving Repr, DecidableEq

def fiveStep (z : Five) (h : Gap) : Five :=
  let F := fun x => x + (h x).toNat
  let G := fun x => x + (!h x).toNat
  ⟨F z.a, max (F z.b) (G z.d), max (F z.c) (G z.e), G z.a, max (G z.b) (F z.d)⟩

def five (H : Stream) : Nat → Five
  | 0 => ⟨0,0,0,0,0⟩
  | t+1 => fiveStep (five H t) (H t)

structure FiveExact (A : Matrix) (t : Nat) (z : Five) : Prop where
  a : Top A t (Fixed t 0 false) z.a
  b : Top A t (Fixed t 1 false) z.b
  c : Top A t (Fixed t 2 false) z.c
  d : Top A t (Fixed t 0 true) z.d
  e : Top A t (Fixed t 1 true) z.e

theorem five_exact (A : Matrix) (t : Nat) : FiveExact A t (five (gaps A) t) := by
  induction t with
  | zero => constructor <;> exact initial_fixed _ _ _
  | succ t h =>
    constructor
    · simpa [five,fiveStep,advance] using fixed_zero h.a false
    · simpa [five,fiveStep,advance] using fixed_more h.b h.d false
    · simpa [five,fiveStep,advance] using fixed_more h.c h.e false
    · simpa [five,fiveStep,advance] using fixed_zero h.a true
    · simpa [five,fiveStep,advance] using fixed_more h.b h.d true

def Five.live (z : Five) (r : Nat) : Prop :=
  z.a < r ∧ z.b < r ∧ z.c < r ∧ z.d < r ∧ z.e < r

theorem five_criterion (A : Matrix) (t r : Nat) :
    (five (gaps A) t).live r ↔ Neighborly A r t 2 := by
  have h := five_exact A t
  rw [neighborly_iff]
  constructor
  · rintro ⟨_,_,c,_,e⟩ f hf
    rw [weight] at hf
    cases he : f t with
    | false => exact Nat.lt_of_le_of_lt (h.c.upper f ⟨he,by simp [he] at hf; exact hf⟩) c
    | true => exact Nat.lt_of_le_of_lt (h.e.upper f ⟨he,by simp [he] at hf; exact hf⟩) e
  · intro safe
    have small {b m : Nat} {e : Bool} (P : Top A t (Fixed t b e) m) (h : b + e.toNat ≤ 2) :
        m < r := by
      obtain ⟨f,⟨he,cost⟩,eq⟩ := P.attain
      rw [← eq]
      exact safe f (by rw [weight,he]; omega)
    exact ⟨small h.a (by decide), small h.b (by decide), small h.c (by decide),
           small h.d (by decide), small h.e (by decide)⟩

/-- The second representation stores *all* possible endpoints of
    histories attaining the maximum under a total flip budget. -/
structure Level where
  m : Nat
  ends : Bool → Bool

def Within (t b : Nat) (f : Mask) : Prop := weight f (t+1) ≤ b

structure Exact (A : Matrix) (t b : Nat) (z : Level) : Prop where
  top : Top A t (Within t b) z.m
  ties : ∀ e, z.ends e = true ↔ ∃ f, Within t b f ∧ f t = e ∧ run A t f = z.m

def need (p d : Bool) := !(p ^^ d)
def bid (z : Level) (h : Gap) (d : Bool) : Nat :=
  z.m + (z.ends (need (h z.m) d)).toNat

theorem inc_iff (p e d : Bool) : ((p ^^ e ^^ d) = true) ↔ (e = need p d) := by
  decide +revert

/-- If a history is behind, it can at best tie. Otherwise its old
    endpoint is certified by the tie set. -/
theorem bid_exact {A : Matrix} {t b : Nat} {z : Level} (E : Exact A t b z) (d : Bool) :
    Top A (t+1) (Fixed (t+1) b d) (bid z (gaps A t) d) := by
  constructor
  · rintro f ⟨hd,hf⟩
    have bound := E.top.upper f hf
    rw [run_next,hd]
    unfold advance bid
    by_cases eq : run A t f = z.m
    · rw [eq]
      cases he : (gaps A t z.m ^^ f t ^^ d) with
      | false => simp
      | true =>
        have tie : z.ends (need (gaps A t z.m) d) = true :=
          (E.ties _).mpr ⟨f,hf,(inc_iff _ _ _).mp he,eq⟩
        simp [tie]
    · cases (gaps A t (run A t f) ^^ f t ^^ d) <;> simp <;> omega
  · cases he : z.ends (need (gaps A t z.m) d) with
    | true =>
      obtain ⟨f,hf,hl,eq⟩ := (E.ties _).mp he
      refine ⟨appendFlag f t d,⟨by simp [appendFlag],?_⟩,?_⟩
      · rw [append_weight _ _ _ (by omega)]; exact hf
      · rw [append_run,eq]
        unfold advance bid
        rw [he,(inc_iff _ _ _).mpr hl]
    | false =>
      obtain ⟨f,hf,eq⟩ := E.top.attain
      have no : (gaps A t z.m ^^ f t ^^ d) = false := by
        cases h : (gaps A t z.m ^^ f t ^^ d) with
        | false => rfl
        | true =>
          have := (E.ties _).mpr ⟨f,hf,(inc_iff _ _ _).mp h,eq⟩
          simp [he] at this
      refine ⟨appendFlag f t d,⟨by simp [appendFlag],?_⟩,?_⟩
      · rw [append_weight _ _ _ (by omega)]; exact hf
      · rw [append_run,eq]
        unfold advance bid
        rw [he,no]

def joinBids (x y : Nat) : Level :=
  ⟨max x y,fun e => if e then decide (x ≤ y) else decide (y ≤ x)⟩

theorem join_exact {A : Matrix} {t b u v : Nat}
    (P : Top A t (Fixed t (b+1) false) u)
    (Q : Top A t (Fixed t b true) v) :
    Exact A t (b+1) (joinBids u v) := by
  have splitF (f : Mask) (h : Within t (b+1) f) (e : f t = false) : Fixed t (b+1) false f :=
    ⟨e, by simpa [Within,weight,e] using h⟩
  have splitT (f : Mask) (h : Within t (b+1) f) (e : f t = true) : Fixed t b true f :=
    ⟨e, by simpa [Within,weight,e] using h⟩
  obtain ⟨f,⟨fe,fc⟩,fx⟩ := P.attain
  obtain ⟨g,⟨ge,gc⟩,gx⟩ := Q.attain
  have fw : Within t (b+1) f := by simp [Within,weight,fe,fc]
  have gw : Within t (b+1) g := by simp [Within,weight,ge,gc]
  constructor
  · constructor
    · intro a ha
      cases ea : a t with
      | false => exact Nat.le_trans (P.upper a (splitF a ha ea)) (Nat.le_max_left _ _)
      | true => exact Nat.le_trans (Q.upper a (splitT a ha ea)) (Nat.le_max_right _ _)
    · rcases Nat.le_total u v with h|h
      · exact ⟨g,gw,gx.trans (Nat.max_eq_right h).symm⟩
      · exact ⟨f,fw,fx.trans (Nat.max_eq_left h).symm⟩
  · intro e
    cases e with
    | false =>
      simp only [joinBids,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
      constructor
      · intro h; exact ⟨f,fw,fe,fx.trans (Nat.max_eq_left h).symm⟩
      · rintro ⟨a,ha,ea,h⟩; have := P.upper a (splitF a ha ea); omega
    | true =>
      simp only [joinBids,↓reduceIte,decide_eq_true_eq]
      constructor
      · intro h; exact ⟨g,gw,ge,gx.trans (Nat.max_eq_right h).symm⟩
      · rintro ⟨a,ha,ea,h⟩; have := Q.upper a (splitT a ha ea); omega

def onlyFalse (u : Nat) : Level := ⟨u,fun e => !e⟩

theorem only_exact {A : Matrix} {t u : Nat}
    (P : Top A t (Fixed t 0 false) u) : Exact A t 0 (onlyFalse u) := by
  have eq (f : Mask) : Within t 0 f ↔ Fixed t 0 false f := by
    cases e : f t <;> simp [Within,Fixed,weight,e]
  obtain ⟨f,hf,h⟩ := P.attain
  constructor
  · exact ⟨fun g hg => P.upper g ((eq g).mp hg), f, (eq f).mpr hf,h⟩
  · intro d
    constructor
    · intro hd
      have he : d = false := by simpa [onlyFalse] using hd
      exact ⟨f,(eq f).mpr hf,hf.1.trans he.symm,h⟩
    · rintro ⟨g,hg,he,_⟩
      rw [← he, ((eq g).mp hg).1]; rfl

def levels (H : Stream) : Nat → Nat → Level
  | 0, 0 => onlyFalse 0
  | 0, _+1 => joinBids 0 0
  | t+1, 0 => onlyFalse (bid (levels H t 0) (H t) false)
  | t+1, b+1 => joinBids (bid (levels H t (b+1)) (H t) false)
                           (bid (levels H t b) (H t) true)

/-- Keeping the three levels b = 0, 1, 2 suffices at k = 2. -/
theorem levels_exact (A : Matrix) (t b : Nat) : Exact A t b (levels (gaps A) t b) := by
  induction t generalizing b with
  | zero =>
    cases b with
    | zero => exact only_exact (initial_fixed A 0 false)
    | succ b => exact join_exact (initial_fixed A (b+1) false) (initial_fixed A b true)
  | succ t ih =>
    cases b with
    | zero => exact only_exact (bid_exact (ih 0) false)
    | succ b => exact join_exact (bid_exact (ih (b+1)) false) (bid_exact (ih b) true)

theorem budget_criterion (A : Matrix) (r t k : Nat) :
    (levels (gaps A) t k).m < r ↔ Neighborly A r t k := by
  rw [neighborly_iff]
  have e := (levels_exact A t k).top
  constructor
  · intro h f hf; exact Nat.lt_of_le_of_lt (e.upper f hf) h
  · intro safe
    obtain ⟨f,hf,eq⟩ := e.attain
    rw [← eq]; exact safe f hf

theorem machines_agree (A : Matrix) (r t : Nat) :
    (five (gaps A) t).live r ↔ (levels (gaps A) t 2).m < r :=
  (five_criterion A t r).trans (budget_criterion A r t 2).symm

/-- Once a prefix has failed, no continuation can restore it. Truncate
    the flip mask to keep the original cost on the longer prefix. -/
theorem reject_permanent (A : Matrix) (r t k u : Nat) (tu : t ≤ u)
    (h : ¬ Neighborly A r t k) : ¬ Neighborly A r u k := by
  intro later
  apply h
  rw [neighborly_iff]
  intro f hf
  let g : Mask := fun i => if i ≤ t then f i else false
  have e (i : Nat) (hi : i ≤ t) : g i = f i := by simp [g,hi]
  have cost : weight g (u+1) ≤ k := by
    rw [weight_tail g (Nat.succ_le_succ tu) (by
      intro l hl; simp [g,show ¬ l ≤ t by omega])]
    rw [weight_congr g f (t+1) (fun i hi => e i (by omega))]
    exact hf
  have small := (neighborly_iff A r u k).mp later g cost
  change run A t f < r
  rw [← run_congr A t g f e]
  exact Nat.lt_of_le_of_lt (scan_mono (twist A g) tu) small

end SAIL.Lawrence

-- Counts
/-
S.A.I.L. Research | Michael S. Moniz | 18 December 2026
The count over all labeled reorientations equals twice the number
of surviving difference words for either abstract machine.
-/


namespace SAIL.Lawrence

/-- Replace one bit without making assumptions on the tail. -/
def put (f : Mask) (i : Nat) (b : Bool) : Mask :=
  fun j => if j = i then b else f j

/-- Sum over all 2^n labeled choices for bits 0,...,n-1, with zero tail.
    The outer recursion removes the last bit and adds its two branches. -/
def cube : Nat → (Mask → Nat) → Nat
  | 0, W => W (fun _ => false)
  | n+1, W => cube n (fun f => W (put f n false) + W (put f n true))

def diff (f : Mask) : Mask := fun i => f i ^^ f (i+1)
def input (A : Matrix) (q : Mask) : Stream := fun t i => gaps A t i ^^ q t

theorem gap_twist (A : Matrix) (f : Mask) : gaps (twist A f) = input A (diff f) := by
  funext t i
  simp only [gaps,twist,input,diff]
  generalize A i t = a; generalize A i (t+1) = b
  generalize f t = x; generalize f (t+1) = y
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

def Local (t : Nat) (W : Mask → Nat) : Prop :=
  ∀ f g, (∀ i, i < t → f i = g i) → W f = W g

theorem diff_append (t : Nat) (f : Mask) (b : Bool) (i : Nat) (h : i < t+1) :
    diff (put f (t+1) b) i = put (diff f) t (f t ^^ b) i := by
  by_cases e : i = t
  · simp [e,diff,put]
  · simp [diff,put,e,show i ≠ t+1 by omega,show i+1 ≠ t+1 by omega]

theorem two_to_one (t : Nat) (W : Mask → Nat) (h : Local t W) :
    cube (t+1) (fun f => W (diff f)) = 2 * cube t W := by
  induction t generalizing W with
  | zero =>
    rw [cube,cube,cube]
    have same (f : Mask) : W f = W (fun _ => false) := h _ _ (by intro i hi; omega)
    rw [same (diff _), same (diff _)]
    omega
  | succ t ih =>
    let V : Mask → Nat := fun f => W (put f t false) + W (put f t true)
    have hv : Local t V := by
      intro f g he
      have aux (b : Bool) : W (put f t b) = W (put g t b) := by
        apply h
        intro i hi
        by_cases e : i = t
        · simp [e,put]
        · simp [put,e,he i (by omega)]
      dsimp only [V]
      rw [aux false,aux true]
    rw [cube]
    change _ = 2 * cube t V
    rw [← ih V hv]
    apply congrArg (cube (t+1))
    funext f
    have eq (b : Bool) := h _ _ (diff_append t f b)
    dsimp only [V]
    rw [eq false,eq true]
    cases f t <;> simp [Nat.add_comm]

/-- A finite count specified from the signed minors, using a classical
    indicator only in the specification. Neither evaluator uses choice. -/
noncomputable def count (A : Matrix) (r t k : Nat) : Nat := by
  classical
  exact cube (t+1) (fun f => if Neighborly (twist A f) r t k then 1 else 0)

def fiveFlag (z : Five) (r : Nat) : Nat :=
  if z.a < r ∧ z.b < r ∧ z.c < r ∧ z.d < r ∧ z.e < r then 1 else 0

def firstTest (A : Matrix) (r t : Nat) (q : Mask) : Nat := fiveFlag (five (input A q) t) r
def secondTest (A : Matrix) (r t k : Nat) (q : Mask) : Nat :=
  if (levels (input A q) t k).m < r then 1 else 0

theorem levels_prefix (A : Matrix) (t k : Nat) (f g : Mask)
    (h : ∀ i, i < t → f i = g i) : levels (input A f) t k = levels (input A g) t k := by
  induction t generalizing k with
  | zero => cases k <;> rfl
  | succ t ih =>
    have a : input A f t = input A g t := by
      funext i; simp [input,h t (by omega)]
    have e (j : Nat) := ih j (fun i hi => h i (by omega))
    cases k <;> simp only [levels,a,e]

theorem five_prefix (A : Matrix) (t : Nat) (f g : Mask)
    (h : ∀ i, i < t → f i = g i) : five (input A f) t = five (input A g) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have a : input A f t = input A g t := by
      funext i; simp [input,h t (by omega)]
    rw [five,five,ih (fun i hi => h i (by omega)),a]

theorem count_budget (A : Matrix) (r t k : Nat) :
    count A r t k = 2 * cube t (secondTest A r t k) := by
  classical
  have h : Local t (secondTest A r t k) := by
    intro f g e
    unfold secondTest
    rw [levels_prefix A t k f g e]
  rw [← two_to_one t _ h]
  unfold count
  apply congrArg (cube (t+1))
  funext f
  simp only [secondTest,← budget_criterion, gap_twist]

theorem count_five (A : Matrix) (r t : Nat) :
    count A r t 2 = 2 * cube t (firstTest A r t) := by
  classical
  have h : Local t (firstTest A r t) := by
    intro f g e
    unfold firstTest
    rw [five_prefix A t f g e]
  rw [← two_to_one t _ h]
  unfold count
  apply congrArg (cube (t+1))
  funext f
  simp only [firstTest, fiveFlag,← five_criterion,gap_twist,Five.live]

end SAIL.Lawrence

-- Boards
/-
S.A.I.L. Research | Michael S. Moniz | 18 December 2026
Insensitivity to inactive rows, and invariance under a common gap toggle.
-/


namespace SAIL.Lawrence

/-- Before gap j, at most j rows are matched. To reach r after t gaps,
    a scan at row i still needs r-i advances. -/
def Active (r t j i : Nat) := j < t ∧ i < r ∧ i ≤ j ∧ r + j ≤ i + t

def Agree (A B : Matrix) (r t : Nat) : Prop :=
  ∀ j i, Active r t j i → gaps A j i = gaps B j i

theorem scan_bound (A : Matrix) (j t : Nat) (h : j ≤ t) :
    scan A t + j ≤ scan A j + t := by
  induction t with
  | zero => have e : j = 0 := by omega
            simp [e]
  | succ t ih =>
    by_cases e : j = t+1
    · subst j; exact Nat.le_refl _
    have := ih (by omega)
    rw [scan.eq_2 A t]
    split <;> omega

theorem scan_by_gaps (A : Matrix) (j : Nat) :
    scan A (j+1) = scan A j + (gaps A j (scan A j)).toNat := by
  rw [scan]; unfold gaps
  cases A (scan A j) j <;> cases A (scan A j) (j+1) <;> rfl

theorem transfer_hit {A B : Matrix} {r t : Nat} (eq : Agree A B r t)
    (hit : r ≤ scan A t) : r ≤ scan B t := by
  have aux : ∀ j, j ≤ t → r ≤ scan B j ∨ scan B j = scan A j := by
    intro j hj
    induction j with
    | zero => exact Or.inr rfl
    | succ j ih =>
      rcases ih (by omega) with reached|same
      · exact Or.inl (Nat.le_trans reached (scan_step B j))
      by_cases done : r ≤ scan B j
      · exact Or.inl (Nat.le_trans done (scan_step B j))
      have lo := scan_bound A j t (by omega)
      have hi := scan_bound A 0 j (by omega)
      rw [scan.eq_1] at hi
      have act : Active r t j (scan A j) := by unfold Active; omega
      right
      rw [scan_by_gaps B,scan_by_gaps A,same,eq j _ act]
  rcases aux t (Nat.le_refl _) with h|h <;> omega

theorem active_criterion {A B : Matrix} {r t : Nat} (eq : Agree A B r t) (k : Nat) :
    Neighborly A r t k ↔ Neighborly B r t k := by
  have same (f : Mask) : Agree (twist A f) (twist B f) r t := by
    intro j i h
    rw [gap_twist,gap_twist]
    simp only [input,eq j i h]
  rw [neighborly_iff,neighborly_iff]
  constructor
  · intro a f hf
    have rev : Agree (twist B f) (twist A f) r t := fun j i h => (same f j i h).symm
    exact Nat.lt_of_not_ge (fun hit => Nat.not_le_of_gt (a f hf) (transfer_hit rev hit))
  · intro b f hf
    exact Nat.lt_of_not_ge (fun hit => Nat.not_le_of_gt (b f hf) (transfer_hit (same f) hit))

def board (A : Matrix) (i j : Nat) : Bool := gaps A j i ^^ gaps A j (i+1)

/-- For t = n-1 and w = t-r, these are precisely the cells i < r-1,
    1 ≤ j-i ≤ w of the manuscript. -/
def SameBoard (A B : Matrix) (r t : Nat) : Prop :=
  ∀ i j, i+1 < r → i < j → r+j ≤ i+t → board A i j = board B i j

def offsets (A B : Matrix) (r t : Nat) : Mask :=
  fun j => gaps A j (r+j-t) ^^ gaps B j (r+j-t)

theorem xor_rect (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) : (a ^^ c) = (b ^^ d) := by
  revert h
  decide +revert

theorem constant_offset {A B : Matrix} {r t : Nat} (h : SameBoard A B r t)
    (j i : Nat) (act : Active r t j i) :
    (gaps A j i ^^ gaps B j i) = offsets A B r t j := by
  unfold Active at act
  induction i with
  | zero =>
    have bot : r+j-t = 0 := by omega
    simp [offsets,bot]
  | succ i ih =>
    by_cases low : r+j-t = i+1
    · simp [offsets,low]
    have col := h i j (by omega) (by omega) (by omega)
    exact (xor_rect _ _ _ _ col).symm.trans (ih (by omega))

def integrate (q : Mask) : Mask
  | 0 => false
  | j+1 => integrate q j ^^ q j

theorem diff_integrate (q : Mask) : diff (integrate q) = q := by
  funext j
  unfold diff
  rw [integrate.eq_2]
  cases integrate q j <;> cases q j <;> rfl

theorem same_board_shift {A B : Matrix} {r t : Nat} (h : SameBoard A B r t) :
    Agree (twist A (integrate (offsets A B r t))) B r t := by
  intro j i active
  rw [gap_twist,diff_integrate]
  unfold input
  rw [← constant_offset h j i active]
  cases gaps A j i <;> cases gaps B j i <;> rfl

def addMask (f g : Mask) : Mask := fun i => f i ^^ g i

theorem cube_shift (n : Nat) (W : Mask → Nat) (h : Local n W) (z : Mask) :
    cube n (fun f => W (addMask z f)) = cube n W := by
  induction n generalizing W with
  | zero => exact h _ _ (by intro i hi; omega)
  | succ n ih =>
    let V := fun f => W (put f n false) + W (put f n true)
    have hv : Local n V := by
      intro f g e
      have eq (b : Bool) : W (put f n b) = W (put g n b) := by
        apply h
        intro i hi
        by_cases en : i = n
        · simp [put,en]
        · simp [put,en,e i (by omega)]
      dsimp only [V]
      rw [eq false,eq true]
    rw [cube]
    change _ = cube n V
    rw [← ih V hv]
    apply congrArg (cube n)
    funext f
    have eq (b : Bool) : addMask z (put f n b) = put (addMask z f) n (z n ^^ b) := by
      funext i
      by_cases e : i = n <;> simp [put,addMask,e]
    dsimp only [V]
    rw [eq false,eq true]
    cases z n <;> simp [Nat.add_comm]

theorem twist_count (A : Matrix) (r t k : Nat) (z : Mask) :
    count (twist A z) r t k = count A r t k := by
  classical
  let W := fun f => if Neighborly (twist A f) r t k then 1 else 0
  have loc : Local (t+1) W := by
    intro f g e
    have same : Agree (twist A f) (twist A g) r t := by
      intro j i hj
      have := hj.1
      rw [gap_twist,gap_twist]
      simp [input,diff,e j (by omega),e (j+1) (by omega)]
    simp only [W,active_criterion same k]
  have assoc (f : Mask) : twist (twist A z) f = twist A (addMask z f) := by
    funext i j; unfold twist addMask
    cases A i j <;> cases z j <;> cases f j <;> rfl
  change _ = cube (t+1) W
  rw [← cube_shift _ W loc z]
  unfold count
  apply congrArg (cube (t+1))
  funext f
  simp only [W,assoc]

/-- Equality of all active adjacent XORs suffices for equality of
    the labeled counts, even if the matrix entries differ elsewhere. -/
theorem board_count {A B : Matrix} {r t : Nat} (h : SameBoard A B r t) (k : Nat) :
    count A r t k = count B r t k := by
  classical
  let z := integrate (offsets A B r t)
  rw [← twist_count A r t k z]
  unfold count
  apply congrArg (cube (t+1))
  funext f
  have agree : Agree (twist (twist A z) f) (twist B f) r t := by
    intro j i ha
    have h' : gaps (twist A z) j i = gaps B j i := same_board_shift h j i ha
    rw [gap_twist (twist A z),gap_twist B]
    simp only [input,h']
  simp only [active_criterion agree k]

end SAIL.Lawrence

-- Bound
/-
S.A.I.L. Research | Michael S. Moniz | 18 December 2026
A relaxed continuation bound using the five-count machine. The proof
does not require the shortcut for live states too far from rejection.
-/


namespace SAIL.Lawrence

def rows (z : Five) : List Nat := [z.a,z.b,z.c,z.d,z.e]

/-- Assign every row in a list. Repeated rows get a single consistent
    value. Duplicate assignments do not affect a maximum. -/
def assignments : List Nat → List Gap
  | [] => [fun _ => false]
  | i::is => (assignments is).flatMap (fun h => [put h i false, put h i true])

theorem covers (is : List Nat) (h : Gap) :
    ∃ g ∈ assignments is, ∀ i ∈ is, g i = h i := by
  induction is with
  | nil => exact ⟨fun _ => false,by simp [assignments],by simp⟩
  | cons i is ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨put g i (h i),?_,?_⟩
    · rw [assignments,List.mem_flatMap]
      exact ⟨g,hg,by cases h i <;> simp⟩
    · intro j hj
      by_cases hi : j = i
      · simp [put,hi]
      · have hj' : j ∈ is := by simpa [hi] using hj
        simp [put,hi,e j hj']

def best (W : Gap → Nat) : List Gap → Nat
  | [] => 0
  | h::hs => max (W h) (best W hs)

theorem best_lead (W : Gap → Nat) (g : Gap) (hs : List Gap) (a : g ∈ hs) :
    W g ≤ best W hs := by
  induction hs with
  | nil => simp at a
  | cons h hs ih =>
    rw [best]
    rcases List.mem_cons.mp a with e|e
    · subst g; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

def child (z : Five) (h : Gap) (b : Bool) := fiveStep z (fun i => h i ^^ b)

theorem child_eq (z : Five) (g h : Gap) (e : ∀ i ∈ rows z, g i = h i) (b : Bool) :
    child z g b = child z h b := by
  simp only [child,fiveStep,e z.a (by simp [rows]),e z.b (by simp [rows]),
    e z.c (by simp [rows]),e z.d (by simp [rows]),e z.e (by simp [rows])]

theorem dead_child (z : Five) (r : Nat) (h : Gap) (b : Bool) (d : fiveFlag z r = 0) :
    fiveFlag (child z h b) r = 0 := by
  unfold fiveFlag at *
  split at d
  · contradiction
  · split
    · rename_i live
      simp only [child,fiveStep] at live
      omega
    · rfl

/-- Both successors use the *same* mask, so the sum is inside the maximum. -/
def upper (r : Nat) : Nat → Five → Nat
  | 0, z => fiveFlag z r
  | u+1, z =>
      if fiveFlag z r = 0 then 0 else
        best (fun h => upper r u (child z h false) + upper r u (child z h true))
             (assignments (rows z))

theorem upper_dead (z : Five) (r u : Nat) (d : fiveFlag z r = 0) : upper r u z = 0 := by
  cases u <;> simp [upper,d]

theorem loss_nonnegative (z : Five) (r u : Nat) (h : Gap) :
    upper r u (child z h false) + upper r u (child z h true) ≤ upper r (u+1) z := by
  rw [upper.eq_2]
  split
  next d =>
    rw [upper_dead _ _ _ (dead_child z r h false d),upper_dead _ _ _ (dead_child z r h true d)]
    exact Nat.le_refl 0
  next _ =>
    obtain ⟨g,hg,e⟩ := covers (rows z) h
    rw [← child_eq z g h e false,← child_eq z g h e true]
    exact best_lead (fun w => upper r u (child z w false) + upper r u (child z w true)) g _ hg

theorem cube_mono (t : Nat) (V W : Mask → Nat) (h : ∀ q, V q ≤ W q) :
    cube t V ≤ cube t W := by
  induction t generalizing V W with
  | zero => exact h _
  | succ t ih =>
    rw [cube,cube]
    exact ih _ _ (fun q => Nat.add_le_add (h _) (h _))

theorem append_child (A : Matrix) (q : Mask) (s : Nat) (b : Bool) :
    five (input A (put q s b)) (s+1) = child (five (input A q) s) (gaps A s) b := by
  have a : five (input A (put q s b)) s = five (input A q) s :=
    five_prefix A s _ _ (by intro i hi; simp [put,show i ≠ s by omega])
  rw [five,a]
  unfold child
  apply congrArg (fiveStep _)
  funext i
  simp [input,put]

/-- Sum over individual prefix words. Equal states appear as many times
    as their multiplicities in the corresponding histogram. -/
def potential (A : Matrix) (r s u : Nat) :=
  cube s (fun q => upper r u (five (input A q) s))

theorem potential_step (A : Matrix) (r s u : Nat) :
    potential A r (s+1) u ≤ potential A r s (u+1) := by
  unfold potential
  rw [cube]
  apply cube_mono
  intro q
  rw [append_child,append_child]
  exact loss_nonnegative _ _ _ _

theorem count_bound (A : Matrix) (r s u : Nat) :
    count A r (s+u) 2 ≤ 2 * potential A r s u := by
  induction u generalizing s with
  | zero =>
    rw [count_five]
    exact Nat.le_refl _
  | succ u ih =>
    rw [show s + (u+1) = s+1+u by omega]
    exact Nat.le_trans (ih (s+1)) (Nat.mul_le_mul_left _ (potential_step A r s u))

/-- A strict shortfall is required. Equality cannot trigger this rule. -/
theorem strict_prune (A : Matrix) (r s u K : Nat) (h : potential A r s u < K) :
    count A r (s+u) 2 < 2*K := by
  have := count_bound A r s u
  omega

end SAIL.Lawrence

-- Examples
/-
S.A.I.L. Research | Michael S. Moniz | 18 December 2026
Concrete rank-six examples verified by kernel reduction.
These are witnesses, not an exhaustive ranking.
-/


set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace SAIL.Lawrence

def positive : Matrix := fun _ _ => false

/-- Changing the lower right rectangle yields a single adjacent-XOR bit. -/
def oneCell (u v : Nat) : Matrix := fun i j => decide (u < i ∧ v < j)

theorem oneCell_board (u v i j : Nat) :
    board (oneCell u v) i j = true ↔ i = u ∧ j = v := by
  simp only [board,gaps,oneCell]
  by_cases hi : i = u
  · subst i
    by_cases hj : j = v
    · subst j; simp
    · by_cases lt : j < v
      · simp [show ¬v < j by omega,show ¬v < j+1 by omega,hj]
      · simp [show v < j by omega,show v < j+1 by omega,hj]
  · by_cases lt : i < u
    · simp [show ¬u < i by omega,show ¬u < i+1 by omega,hi]
    · simp [show u < i by omega,show u < i+1 by omega,hi]

theorem six_positive : count positive 6 8 2 = 18 := by
  rw [count_five]
  decide +kernel

theorem six_left : count (oneCell 2 3) 6 8 2 = 14 := by
  rw [count_five]
  decide +kernel

theorem six_right : count (oneCell 2 4) 6 8 2 = 14 := by
  rw [count_five]
  decide +kernel

theorem gap_examples :
    count positive 6 8 2 = count (oneCell 2 3) 6 8 2 + 4 ∧
    count (oneCell 2 3) 6 8 2 = count (oneCell 2 4) 6 8 2 := by
  rw [six_positive,six_left,six_right]
  exact ⟨rfl,rfl⟩

end SAIL.Lawrence

-- Final
/- A genuine threshold tie on a completed rank-six board. -/



namespace SAIL.Lawrence

theorem final_potential (A : Matrix) (r t : Nat) :
    count A r t 2 = 2 * potential A r t 0 := count_five A r t

theorem threshold_tie : potential positive 6 8 0 = 9 ∧ count positive 6 8 2 = 2*9 := by
  have score := six_positive
  have eq := final_potential positive 6 8
  omega

theorem false_weak_rule :
    ¬ (∀ (A : Matrix) (r s u K : Nat), potential A r s u ≤ K → count A r (s+u) 2 < 2*K) := by
  intro bad
  have lt := bad positive 6 8 0 9 (Nat.le_of_eq threshold_tie.1)
  exact (Nat.not_lt_of_ge (Nat.le_of_eq threshold_tie.2.symm)) lt

end SAIL.Lawrence

-- Kernel dependency audit
#print axioms SAIL.Lawrence.prod_congr
#print axioms SAIL.Lawrence.prod_one
#print axioms SAIL.Lawrence.adjacent
#print axioms SAIL.Lawrence.xor_step
#print axioms SAIL.Lawrence.cross_iff
#print axioms SAIL.Lawrence.scan_step
#print axioms SAIL.Lawrence.scan_mono
#print axioms SAIL.Lawrence.same_row
#print axioms SAIL.Lawrence.label_le
#print axioms SAIL.Lawrence.witness_bound
#print axioms SAIL.Lawrence.scan_witness
#print axioms SAIL.Lawrence.scan_iff
#print axioms SAIL.Lawrence.greedy_circuit
#print axioms SAIL.Lawrence.weight_mono
#print axioms SAIL.Lawrence.weight_congr
#print axioms SAIL.Lawrence.weight_tail
#print axioms SAIL.Lawrence.restrict_cost
#print axioms SAIL.Lawrence.extend_flags
#print axioms SAIL.Lawrence.solve_flip
#print axioms SAIL.Lawrence.neighborly_iff
#print axioms SAIL.Lawrence.advance_mono
#print axioms SAIL.Lawrence.gap_change
#print axioms SAIL.Lawrence.run_next
#print axioms SAIL.Lawrence.run_congr
#print axioms SAIL.Lawrence.append_old
#print axioms SAIL.Lawrence.append_run
#print axioms SAIL.Lawrence.append_weight
#print axioms SAIL.Lawrence.initial_fixed
#print axioms SAIL.Lawrence.follow
#print axioms SAIL.Lawrence.fixed_zero
#print axioms SAIL.Lawrence.fixed_more
#print axioms SAIL.Lawrence.five_exact
#print axioms SAIL.Lawrence.five_criterion
#print axioms SAIL.Lawrence.inc_iff
#print axioms SAIL.Lawrence.bid_exact
#print axioms SAIL.Lawrence.join_exact
#print axioms SAIL.Lawrence.only_exact
#print axioms SAIL.Lawrence.levels_exact
#print axioms SAIL.Lawrence.budget_criterion
#print axioms SAIL.Lawrence.machines_agree
#print axioms SAIL.Lawrence.reject_permanent
#print axioms SAIL.Lawrence.gap_twist
#print axioms SAIL.Lawrence.diff_append
#print axioms SAIL.Lawrence.two_to_one
#print axioms SAIL.Lawrence.levels_prefix
#print axioms SAIL.Lawrence.five_prefix
#print axioms SAIL.Lawrence.count_budget
#print axioms SAIL.Lawrence.count_five
#print axioms SAIL.Lawrence.scan_bound
#print axioms SAIL.Lawrence.scan_by_gaps
#print axioms SAIL.Lawrence.transfer_hit
#print axioms SAIL.Lawrence.active_criterion
#print axioms SAIL.Lawrence.xor_rect
#print axioms SAIL.Lawrence.constant_offset
#print axioms SAIL.Lawrence.diff_integrate
#print axioms SAIL.Lawrence.same_board_shift
#print axioms SAIL.Lawrence.cube_shift
#print axioms SAIL.Lawrence.twist_count
#print axioms SAIL.Lawrence.board_count
#print axioms SAIL.Lawrence.covers
#print axioms SAIL.Lawrence.best_lead
#print axioms SAIL.Lawrence.child_eq
#print axioms SAIL.Lawrence.dead_child
#print axioms SAIL.Lawrence.upper_dead
#print axioms SAIL.Lawrence.loss_nonnegative
#print axioms SAIL.Lawrence.cube_mono
#print axioms SAIL.Lawrence.append_child
#print axioms SAIL.Lawrence.potential_step
#print axioms SAIL.Lawrence.count_bound
#print axioms SAIL.Lawrence.strict_prune
#print axioms SAIL.Lawrence.oneCell_board
#print axioms SAIL.Lawrence.six_positive
#print axioms SAIL.Lawrence.six_left
#print axioms SAIL.Lawrence.six_right
#print axioms SAIL.Lawrence.gap_examples
#print axioms SAIL.Lawrence.final_potential
#print axioms SAIL.Lawrence.threshold_tie
#print axioms SAIL.Lawrence.false_weak_rule
