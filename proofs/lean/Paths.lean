/-
S.A.I.L. Research · Michael S. Moniz · Abstract foundations supplement 0.5
Local paths used in the proof of signed circuit elimination.
-/
import SAIL_Roudneff_Foundation_v0_1
set_option autoImplicit false
namespace SAIL.Lawrence.OM

abbrev Pt := Nat × Bool
abbrev Seq := Nat → Pt

def shade (A : Matrix) (i : Nat) (a : Pt) := A i a.1 ^^ a.2
def Path (A : Matrix) (r : Nat) (x : Seq) :=
  ∀ i, i < r → (x i).1 < (x (i+1)).1 ∧ shade A i (x i) ≠ shade A i (x (i+1))

def In (R : Pt → Prop) (r : Nat) (x : Seq) := ∀ i, i ≤ r → R (x i)

variable {A : Matrix} {r i j k t : Nat} {x y z : Seq} {R : Pt → Prop}

theorem Path.cut (h : Path A r x) (b : i ≤ r) : Path A i x :=
  fun k hk => h k (by omega)

theorem Path.le (h : Path A r x) (a : i ≤ j) (b : j ≤ r) : (x i).1 ≤ (x j).1 :=
  label_le (fun n => (x n).1) (fun n hn => (h n hn).1) a b

theorem Path.lt (h : Path A r x) (a : i < j) (b : j ≤ r) : (x i).1 < (x j).1 :=
  Nat.lt_of_lt_of_le (h i (by omega)).1 (h.le a b)

theorem opposite {a b : Pt} (e : a.1 = b.1) (s : a.2 ≠ b.2) (A : Matrix) (k : Nat) :
    shade A k a ≠ shade A k b := by
  unfold shade
  rw [e]
  simpa using s

theorem binary {a b c : Bool} (h : a ≠ b) : c ≠ a ∨ c ≠ b := by
  by_cases p : c = a
  · exact Or.inr (p ▸ h)
  · exact Or.inl p

theorem other_pair {a b c d : Bool} (p : a ≠ b) (q : c ≠ d) (u : b ≠ d) : a ≠ c := by
  revert p q u; decide +revert

/-- Glue two paths across one valid transition. -/
theorem join (hx : Path A k x) (hy : Path A r y) (hr : k < r)
    (vx : In R k x) (vy : ∀ m, k < m → m ≤ r → R (y m))
    (a : (x k).1 < (y (k+1)).1) (b : shade A k (x k) ≠ shade A k (y (k+1))) :
    ∃ z, Path A r z ∧ In R r z ∧ z r = y r := by
  let z : Seq := fun m => if m ≤ k then x m else y m
  refine ⟨z,?_,?_,if_neg (by omega)⟩
  · intro m hm
    by_cases lt : m < k
    · simpa only [z,if_pos (Nat.le_of_lt lt),if_pos (show m+1 ≤ k by omega)] using hx m lt
    by_cases eq : m = k
    · subst m
      simpa [z,show ¬ k+1 ≤ k by omega] using And.intro a b
    simpa only [z,if_neg (show ¬ m ≤ k by omega),if_neg (show ¬ m+1 ≤ k by omega)] using hy m hm
  · intro m hm
    unfold z
    split
    · exact vx m (by omega)
    · exact vy m (by omega) hm

theorem extend (hx : Path A k x) (vx : In R k x) (a : Pt) (v : R a)
    (l : (x k).1 < a.1) (c : shade A k (x k) ≠ shade A k a) :
    ∃ z, Path A (k+1) z ∧ In R (k+1) z ∧ z (k+1) = a := by
  let z : Seq := fun m => if m ≤ k then x m else a
  refine ⟨z,?_,?_,if_neg (by omega)⟩
  · intro m hm
    by_cases lt : m < k
    · simpa only [z,if_pos (Nat.le_of_lt lt),if_pos (show m+1 ≤ k by omega)] using hx m lt
    have eq : m = k := by omega
    subst m; simpa [z,show ¬ k+1 ≤ k by omega] using And.intro l c
  · intro m hm
    unfold z
    split
    · exact vx m (by omega)
    · exact v

/-- A prefix ending strictly before x[k] can catch the tail or stay one
    position behind. In the second case repeat on the next row. -/
theorem catch_tail {k : Nat} {z : Seq} (h : Path A r x) (b : k ≤ r) (hR : ∀ m, k ≤ m → m ≤ r → R (x m))
    (g : Path A k z) (v : In R k z) (l : (z k).1 < (x k).1) :
    ∃ w, Path A r w ∧ In R r w := by
  by_cases e : k = r
  · subst k; exact ⟨z,g,v⟩
  have lt : k < r := by omega
  obtain ⟨u,s⟩ := h k lt
  rcases binary (c:=shade A k (z k)) s with good|good
  · obtain ⟨w,p,q,eq⟩ := extend g v (x k) (hR k (by omega) b) l good
    exact catch_tail (k:=k+1) (z:=w) h lt (fun m a => hR m (by omega)) p q (by rw [eq]; exact u)
  · obtain ⟨w,p,q,_⟩ := join g h lt v (fun m a => hR m (by omega)) (Nat.lt_trans l u) good
    exact ⟨w,p,q⟩
termination_by r-k
decreasing_by omega

theorem unequal (hx : Path A r x) (hy : Path A r y)
    (ij : i < j) (jr : j ≤ r) (e : (x i).1 = (y j).1) (s : (x i).2 ≠ (y j).2)
    (vx : ∀ m, i < m → m ≤ r → R (x m)) (vy : ∀ m, m < j → R (y m)) :
    ∃ w, Path A r w ∧ In R r w := by
  cases j with
  | zero => omega
  | succ k =>
    have l := (hy k jr).1
    have v : In R k y := fun m hm => vy m (by omega)
    by_cases p : i = k
    · subst i
      have a := hx k jr
      have c : shade A k (y k) ≠ shade A k (x (k+1)) :=
        other_pair (hy k jr).2 (Ne.symm a.2) (Ne.symm (opposite e s A k))
      obtain ⟨w,f,g,_⟩ := join (hy.cut (by omega)) hx jr v vx (by omega) c
      exact ⟨w,f,g⟩
    · have less := hx.lt (show i < k by omega) (by omega)
      exact catch_tail hx (by omega) (fun m a => vx m (by omega)) (hy.cut (by omega)) v (by omega)

end SAIL.Lawrence.OM
