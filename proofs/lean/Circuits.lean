/-
Abstract signed circuits and the dictionary between increasing supports,
Lawrence deleted minors and paths. none = 0, some false = +, some true = −.
Use zero extension outside the interval 0,...,t.
-/
import Paths
set_option autoImplicit false
namespace SAIL.Lawrence.OM

abbrev Vec := Nat → Option Bool
abbrev Family := Vec → Prop
def neg (v : Vec) : Vec := fun j => (v j).map (!·)
def Present (v : Vec) (j : Nat) := ∃ b, v j = some b
def Sub (v w : Vec) := ∀ j, Present v j → Present w j
def Removed (v w : Vec) (e : Nat) (p : Pt) :=
  p.1 ≠ e ∧ (v p.1 = some p.2 ∨ w p.1 = some p.2)

/-- The abstract signed-circuit axioms on a finite interval.
    No matrix, order of a support, or formula for a sign occurs here. -/
structure Axioms (t : Nat) (C : Family) : Prop where
  ground : ∀ v, C v → ∀ j, t < j → v j = none
  C0 : ¬ C (fun _ => none)
  C1 : ∀ v, C v → C (neg v)
  C2 : ∀ v w, C v → C w → Sub v w → v = w ∨ v = neg w
  C3 : ∀ v w, C v → C w → v ≠ neg w → ∀ e b,
    v e = some b → w e = some (!b) →
    ∃ u, C u ∧ u e = none ∧ ∀ j a, u j = some a → v j = some a ∨ w j = some a

structure OrientedMatroid (t : Nat) where
  circuits : Family
  laws : Axioms t circuits

def Graph (r : Nat) (x : Seq) (v : Vec) :=
  ∀ j a, v j = some a ↔ ∃ i, i ≤ r ∧ (x i).1 = j ∧ (x i).2 = a

def word (A : Matrix) (r : Nat) (l : Labels) (b : Bool) : Seq :=
  fun i => (l i,sign A l r i ^^ b)

/-- Both signs of every circuit computed by the earlier deleted-minor formula. -/
def circuits (A : Matrix) (r t : Nat) : Family :=
  fun v => ∃ l, Support l r t ∧ ∃ b, Graph r (word A r l b) v

variable {r t i j : Nat} {A : Matrix} {x y : Seq} {v w : Vec} {l m : Labels}

theorem Graph.atPos (g : Graph r x v) (h : i ≤ r) : v (x i).1 = some (x i).2 :=
  (g _ _).mpr ⟨i,h,rfl,rfl⟩

theorem vec_eq (h : ∀ j b, v j = some b ↔ w j = some b) : v = w := by
  funext j
  cases a : v j with
  | some b => exact ((h j b).mp a).symm
  | none =>
    cases b : w j with
    | none => rfl
    | some c => have := (h j c).mpr b; rw [a] at this; contradiction

theorem Graph.congr (g : Graph r x v) (e : ∀ i, i ≤ r → x i = y i) : Graph r y v := by
  intro j a
  rw [g]
  constructor <;> rintro ⟨i,h,l,b⟩ <;> exact ⟨i,h,by simpa [e i h] using l,by simpa [e i h] using b⟩

theorem Path.inj (h : Path A r x) (u : i ≤ r) (z : j ≤ r)
    (e : (x i).1 = (x j).1) : i = j := by
  by_cases a : i < j
  · have := h.lt a z; omega
  by_cases b : j < i
  · have := h.lt b u; omega
  omega

theorem has_graph (h : Path A r x) : ∃ v, Graph r x v := by
  classical
  let P := fun j i => i ≤ r ∧ (x i).1 = j
  let v : Vec := fun j => if a : ∃ i, P j i then some (x a.choose).2 else none
  refine ⟨v,fun j b => ?_⟩
  unfold v
  split
  next a =>
    obtain ⟨hi,e⟩ := a.choose_spec
    constructor
    · intro p; exact ⟨_,hi,e,Option.some.inj p⟩
    · rintro ⟨i,u,l,c⟩
      rw [h.inj hi u (e.trans l.symm),c]
  next a =>
    constructor
    · intro p; contradiction
    · rintro ⟨i,u,l,_⟩; exact False.elim (a ⟨i,u,l⟩)

theorem word_path (A : Matrix) (h : Support l r t) (b : Bool) :
    Path A r (word A r l b) := by
  intro i hi
  refine ⟨h.1 i hi,?_⟩
  unfold shade word
  apply (xor_step _ _ _ _ _ _ (adjacent A l r i hi)).mp
  simp

def cols (x : Seq) : Labels := fun i => (x i).1

theorem path_word (h : Path A r x) : ∃ b, ∀ i, i ≤ r → x i = word A r (cols x) b i := by
  let b := sign A (cols x) r 0 ^^ (x 0).2
  have same (i : Nat) (hi : i ≤ r) : (sign A (cols x) r i ^^ (x i).2) = b := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact ((xor_step _ _ _ _ _ _ (adjacent A (cols x) r i hi)).mpr (h i hi).2).symm.trans
        (ih (by omega))
  exact ⟨b,fun i hi => Prod.ext rfl ((solve_flip _ _ _).mp (same i hi)).symm⟩

theorem path_iff : circuits A r t v ↔
    ∃ x, Path A r x ∧ (∀ i, i ≤ r → (x i).1 ≤ t) ∧ Graph r x v := by
  constructor
  · rintro ⟨l,h,b,g⟩
    exact ⟨_,word_path A h b,fun i u => Nat.le_trans (label_le l h.1 u (Nat.le_refl _)) h.2,g⟩
  · rintro ⟨x,h,b,g⟩
    obtain ⟨c,d⟩ := path_word h
    exact ⟨cols x,⟨fun i hi => (h i hi).1,b r (Nat.le_refl _)⟩,c,g.congr d⟩

theorem inside (h : circuits A r t v) (u : Present v j) : j ≤ t := by
  obtain ⟨x,_,b,g⟩ := path_iff.mp h
  obtain ⟨c,a⟩ := u
  obtain ⟨i,hi,e,_⟩ := (g j c).mp a
  exact e ▸ b i hi

theorem negative (h : circuits A r t v) : circuits A r t (neg v) := by
  obtain ⟨l,u,b,g⟩ := h
  refine ⟨l,u,!b,fun j a => ?_⟩
  have step : neg v j = some a ↔ v j = some (!a) := by
    unfold neg; cases v j <;> cases a <;> simp
  rw [step,g]
  simp only [word]
  have flip (s : Bool) : (s ^^ b) = (!a) ↔ (s ^^ (!b)) = a := by
    cases s <;> cases a <;> cases b <;> decide
  simp only [flip]

theorem spread {q : Nat → Nat} (h : ∀ a, a < r → q a < q (a+1))
    (a : i ≤ j) (b : j ≤ r) : q i + (j-i) ≤ q j := by
  induction j with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; simp
    have := ih (by omega) (by omega)
    have := h j b; omega

theorem ordered_sub (hl : Support l r t) (hm : Support m r t)
    (u : ∀ i, i ≤ r → ∃ j, j ≤ r ∧ l i = m j) :
    ∀ i, i ≤ r → l i = m i := by
  classical
  let q : Nat → Nat := fun i => if h : i ≤ r then (u i h).choose else 0
  have pos (k : Nat) (h : k ≤ r) : q k ≤ r ∧ l k = m (q k) := by
    simpa only [q,dif_pos h] using (u k h).choose_spec
  have inc (k : Nat) (h : k < r) : q k < q (k+1) := by
    apply Nat.lt_of_not_ge
    intro z
    obtain ⟨a,b⟩ := pos k (by omega)
    have e := (pos (k+1) h).2
    have := label_le m hm.1 z a
    have := hl.1 k h
    omega
  intro i hi
  have lo := spread inc (Nat.zero_le i) hi
  have up := spread inc hi (Nat.le_refl _)
  have := (pos r (Nat.le_refl _)).1
  have eq : q i = i := by omega
  exact (pos i hi).2.trans (congrArg m eq)

theorem minimal (h : circuits A r t v) (u : circuits A r t w) (inc : Sub v w) :
    v = w ∨ v = neg w := by
  obtain ⟨l,a,b,g⟩ := h
  obtain ⟨m,c,d,f⟩ := u
  have eq : ∀ i, i ≤ r → l i = m i := by
    apply ordered_sub a c
    intro i hi
    obtain ⟨s,k⟩ := inc (l i) ⟨_,g.atPos hi⟩
    obtain ⟨j,hj,p,_⟩ := (f _ _).mp k
    exact ⟨j,hj,p.symm⟩
  have se (i : Nat) (hi : i ≤ r) : sign A l r i = sign A m r i := by
    unfold sign minor
    apply congrArg (fun t => parity i ^^ t)
    apply prod_congr
    intro j hj
    rw [eq _ (by split <;> omega)]
  have same (q : Graph r (word A r m b) w) : v = w := by
    have gg : Graph r (word A r m b) v := g.congr (by
      intro i hi; simp only [word,eq i hi,se i hi])
    exact vec_eq (fun j a => (gg j a).trans (q j a).symm)
  by_cases be : b = d
  · subst d; exact Or.inl (same f)
  · right
    have bd : b = !d := by revert be; cases b <;> cases d <;> decide
    have gg : Graph r (word A r m b) v := g.congr (by
      intro i hi; simp only [word,eq i hi,se i hi])
    apply vec_eq
    intro j a
    have step : neg w j = some a ↔ w j = some (!a) := by
      unfold neg; cases w j <;> cases a <;> simp
    rw [step,gg,f,bd]
    have flip (s : Bool) : (s ^^ (!d)) = a ↔ (s ^^ d) = (!a) := by
      cases s <;> cases a <;> cases d <;> decide
    simp only [word,flip]

end SAIL.Lawrence.OM
