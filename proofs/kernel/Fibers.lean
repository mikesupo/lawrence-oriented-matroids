/- A fixed pattern of vertical disagreements has one free color per nonempty column. -/
import Realize
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

noncomputable section
open Classical
def recipe (P : Nat → Nat → Prop) : Tape := fun j b =>
  integrate (fun i => b ^^ integrate (fun u => decide (P u j)) i)

theorem recipe_cells (P : Nat → Nat → Prop) (j i : Nat) (b : Bool) :
    cells (recipe P j b) i = (b ^^ integrate (fun u => decide (P u j)) i) :=
  congrFun (diff_integrate _) i

theorem recipe_colors (P : Nat → Nat → Prop) : Colors (recipe P) := by
  intro j b i
  simp [baseBits,recipe_cells]

theorem recipe_changes (P : Nat → Nat → Prop) (i j : Nat) :
    Changes (recipe P) i j ↔ P i j := by
  simp only [Changes,baseBits,recipe_cells,Bool.false_xor]
  rw [integrate.eq_2]
  generalize integrate (fun u => decide (P u j)) i = d
  by_cases e : P i j <;> cases d <;> simp [e]

def rep (r t : Nat) (A : Matrix) := seqG (normalize (cfg r t) A) 0 t
def catalog (r t : Nat) := boards (cfg r t) t
def howMany (r t : Nat) (Q : Matrix → Prop) :=
  ((catalog r t).filter (fun l => decide (Q (realize l)))).length

theorem mem_rep (r t : Nat) (A : Matrix) : rep r t A ∈ catalog r t :=
  (legal_iff _ _ _).mpr (norm_legal _ _ _ _ (Nat.zero_add t))

theorem rep_eq (r t : Nat) (A B : Matrix) :
    rep r t A = rep r t B ↔ SameBoard A B r t := rep_iff _ _ _

theorem rep_id {r t : Nat} {l : List Gap} (h : l ∈ catalog r t) :
    rep r t (realize l) = l := realizes_self _ _ h

theorem lower_length {α : Type} {xs ys : List α} (no : xs.Nodup)
    (sub : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l,k,e⟩ := List.mem_iff_append.mp (sub x (by simp))
    subst ys
    obtain ⟨hx,tail⟩ := List.nodup_cons.mp no
    have step : xs.length ≤ (l ++ k).length := by
      apply ih tail
      intro a ha
      have h := sub a (by simp [ha])
      have ne : a ≠ x := fun eq => hx (eq ▸ ha)
      simpa [ne] using h
    simp only [List.length_append,List.length_cons] at *
    omega

def make (r t : Nat) (P : Nat → Nat → Prop) (k : Nat) :=
  rep r t (draw (recipe P) (fun j => k.testBit (j-1)))

theorem drawn (P : Nat → Nat → Prop) (b : Mask) (i j : Nat) :
    board (draw (recipe P) b) i j = (b j ^^ baseBits (recipe P) j i) := by
  change cells (gaps (draw _ _) j) i = _
  rw [draw_gaps,recipe_colors]

theorem draw_shape (P : Nat → Nat → Prop) (r t : Nat) (b : Mask) :
    Shape r t (draw (recipe P) b) P := by
  intro i j _
  rw [← recipe_changes P i j]
  unfold D Changes
  rw [drawn,drawn]
  cases b j <;> simp

theorem make_inj {r t : Nat} (a : 2 ≤ r) (g : r+1 ≤ t) (P : Nat → Nat → Prop)
    {k m : Nat} (hk : k < 2^(t-2)) (hm : m < 2^(t-2))
    (eq : make r t P k = make r t P m) : k = m := by
  apply Nat.eq_of_testBit_eq
  intro u
  by_cases b : u < t-2
  · let i := r+(u+1)-t
    have c : Cell r t i (u+1) := by unfold Cell i; omega
    have same := (rep_eq _ _ _ _).mp eq i (u+1) c.1 c.2.1 c.2.2
    rw [drawn,drawn] at same
    simp at same
    exact same
  · have top : 2^(t-2) ≤ 2^u := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk top),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm top)]

theorem make_covers {r t : Nat} (P : Nat → Nat → Prop) (A : Matrix) (h : Shape r t A P) :
    ∃ k, k < 2^(t-2) ∧ make r t P k = rep r t A := by
  have s : Shape r t A (Changes (recipe P)) := by
    intro i j p; rw [recipe_changes]; exact h i j p
  obtain ⟨b,z⟩ := matches_colors _ _ _ _ (recipe_colors P) s
  obtain ⟨k,hk,e⟩ := represent (t-2) (fun u => b (u+1))
  refine ⟨k,hk,(rep_eq _ _ _ _).mpr ?_⟩
  intro i j u v w
  rw [z i j u v w,drawn,drawn,e (j-1) (by omega),show j-1+1=j by omega]

theorem fiber {r t : Nat} (a : 2 ≤ r) (g : r+1 ≤ t) (P : Nat → Nat → Prop) :
    howMany r t (fun A => Shape r t A P) = 2^(t-2) := by
  let L := (catalog r t).filter (fun l => decide (Shape r t (realize l) P))
  let B := (List.range (2^(t-2))).map (make r t P)
  have len : B.length = 2^(t-2) := by simp [B]
  have nb : B.Nodup := by
    unfold B List.Nodup; rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun hk hm ne he => ne (make_inj a g P
      (List.mem_range.mp hk) (List.mem_range.mp hm) he)) List.nodup_range
  have nl : L.Nodup := List.Pairwise.filter _ (no_duplicates _ _)
  change L.length = 2^(t-2)
  rw [← len]
  apply Nat.le_antisymm
  · apply lower_length nl
    intro l hl
    obtain ⟨m,h⟩ := List.mem_filter.mp hl
    obtain ⟨k,b,e⟩ := make_covers P (realize l) (of_decide_eq_true h)
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr b,e.trans (rep_id m)⟩
  · apply lower_length nb
    intro l hl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
    let A := draw (recipe P) (fun j => k.testBit (j-1))
    have m := mem_rep r t A
    apply List.mem_filter.mpr
    refine ⟨m,decide_eq_true ?_⟩
    have h := (rep_eq _ _ _ A).mp (rep_id m)
    intro i j p
    change D (realize (rep r t A)) i j ↔ P i j
    have f := draw_shape P r t (fun j => k.testBit (j-1)) i j p
    change D A i j ↔ _ at f
    unfold D at *
    unfold Pair at p
    rw [h i j (by omega) (by omega) (by omega),h (i+1) j (by omega) (by omega) (by omega)]
    exact f

theorem many_congr {r t : Nat} (P Q : Matrix → Prop) (h : ∀ A, P A ↔ Q A) :
    howMany r t P = howMany r t Q := by
  have e : P = Q := funext fun A => propext (h A)
  rw [e]

theorem many_sum {r t : Nat} (P Q : Matrix → Prop) (ex : ∀ A, P A → Q A → False) :
    howMany r t (fun A => P A ∨ Q A) = howMany r t P + howMany r t Q := by
  unfold howMany
  simp only [← List.countP_eq_length_filter]
  generalize catalog r t = L
  induction L with
  | nil => rfl
  | cons l L ih =>
    by_cases a : P (realize l)
    · have b : ¬ Q (realize l) := ex _ a
      simp only [List.countP_cons,decide_eq_true_eq,ih,if_pos a,if_neg b,if_pos (Or.inl a : P (realize l) ∨ Q (realize l))]; omega
    · by_cases b : Q (realize l) <;> simp only [List.countP_cons,decide_eq_true_eq,ih] <;> simp [a,b] <;> omega
end
end SAIL.Lawrence.Finite.Long
