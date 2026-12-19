/- Translate any prescribed vertical disagreements into a family of streams
   with completely arbitrary column colors. -/
import Boards
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

def draw (H : Tape) (b : Mask) : Matrix := fun i => integrate (fun j => H j (b j) i)
def baseBits (H : Tape) (j : Nat) := cells (H j false)
def Colors (H : Tape) := ∀ j b i, cells (H j b) i = (b ^^ baseBits H j i)
def Changes (H : Tape) (i j : Nat) := baseBits H j i ≠ baseBits H j (i+1)

theorem draw_gaps (H : Tape) (b : Mask) (j : Nat) : gaps (draw H b) j = H j (b j) := by
  funext i
  exact congrFun (diff_integrate (fun k => H k (b k) i)) j

theorem draw_score (r t : Nat) (H : Tape) (b : Mask) :
    F r t (draw H b) = 2 * payoff r root (emit H b 0 t) := by
  have seq (j t : Nat) : seqG (draw H b) j t = emit H b j t := by
    induction t generalizing j with
    | zero => rfl
    | succ t ih => rw [seqG,emit,draw_gaps,ih]
  unfold F
  rw [score,seq]
  simp [payoff,root,total]

theorem matches_colors (r t : Nat) (A : Matrix) (H : Tape) (col : Colors H)
    (s : Shape r t A (Changes H)) :
    ∃ b, SameBoard A (draw H b) r t := by
  let B (j i : Nat) := board A i j ^^ baseBits H j i
  let b : Mask := fun j => B j (lo (cfg r t) j)
  have cc (j : Nat) : constant (cfg r t) j (B j) = true := by
    apply (adjacent_flat _ _ _ _).mpr
    intro i p
    have h := s i j p
    unfold D Changes at h
    unfold B
    revert h
    generalize board A i j = x
    generalize board A (i+1) j = y
    generalize baseBits H j i = u
    generalize baseBits H j (i+1) = v
    cases x <;> cases y <;> cases u <;> cases v <;> decide
  have same : SameBoard A (draw H b) r t := by
    intro i j a d e
    obtain ⟨g,k⟩ := (cell_iff r t i j).mp ⟨a,d,e⟩
    have eq : B j i = b j := (constant_iff _ _ _).mp (cc j) i g k
    change board A i j = cells (gaps (draw H b) j) i
    rw [draw_gaps,col,← eq]
    simp [B]
  exact ⟨b,same⟩

theorem get_colors (r t : Nat) (A : Matrix) (H : Tape) (col : Colors H)
    (s : Shape r t A (Changes H)) :
    ∃ b, F r t A = 2 * payoff r root (emit H b 0 t) := by
  obtain ⟨b,same⟩ := matches_colors r t A H col s
  exact ⟨b,(board_count same 2).trans (draw_score r t H b)⟩

theorem cell_plain (b : Bool) (i : Nat) : cells (plain b) i = b := by
  simp only [cells,plain,parity]; cases b <;> cases parity i <;> rfl

theorem cell_stripe (a : Nat) (b : Bool) (i : Nat) :
    cells (stripe a b) i = (b ^^ decide (i=a)) := by
  simp only [cells,stripe,plain,parity]
  by_cases e : i = a
  · subst i; cases b <;> cases h : parity a <;> simp
  · have g : (a < i+1) = (a < i) := propext (by omega)
    by_cases w : a < i <;> cases b <;> cases h : parity i <;> simp [g,w,e]

theorem pattern_colors (r : Nat) (a : Bool) : Colors (pattern r a) := by
  intro j b i
  unfold baseBits pattern
  split <;> simp [cell_plain,cell_stripe]

theorem stripe_change (a i : Nat) :
    cells (stripe a false) i ≠ cells (stripe a false) (i+1) ↔ i = a ∨ i+1 = a := by
  rw [cell_stripe,cell_stripe]
  by_cases u : i = a
  · simp [u]
  · by_cases v : i+1 = a <;> simp [u,v]

theorem change_near {r t i j : Nat} (p : Pair r t i j) :
    Changes (pattern r true) i j ↔ N r i j := by
  unfold Pair at p
  by_cases e : r = 6
  · by_cases c : j = 3 <;> simp [Changes,baseBits,pattern,nearRow,nearCol,e,N,c,stripe_change,cell_plain] <;> omega
  · by_cases c : j = r-1 <;> simp [Changes,baseBits,pattern,nearRow,nearCol,e,N,c,stripe_change,cell_plain] <;> omega

theorem near_score {r t : Nat} {A : Matrix} (a : 6 ≤ r) (b : r ≤ 17) (u : start r ≤ t)
    (s : Shape r t A (N r)) : F r t A + delta r = M r t := by
  obtain ⟨c,e⟩ := get_colors r t A _ (pattern_colors r true)
    (fun i j p => (s i j p).trans (change_near p).symm)
  rw [e,long_eval a b u]
  exact gap_series a b _

theorem flat_colors {r t : Nat} {A : Matrix} (s : Flat r t A) :
    ∃ b, F r t A = 2 * payoff r root (emit (pattern r false) b 0 t) := by
  apply get_colors _ _ _ _ (pattern_colors _ _)
  intro i j p
  simp [Changes,baseBits,pattern,cell_plain,s i j p]

theorem flat_score {r t : Nat} {A : Matrix} (a : 6 ≤ r) (b : r ≤ 17) (u : start r ≤ t)
    (s : Flat r t A) : F r t A = M r t := by
  obtain ⟨c,e⟩ := flat_colors s
  rw [e,long_eval a b u]; rfl

theorem positive_flat (r t : Nat) : Flat r t positive :=
  (flat_iff _ _ _).mpr (positive_uniform _)

theorem short_score {r t : Nat} {A : Matrix} (a : 6 ≤ r) (b : r ≤ 17) (u : t < start r)
    (s : Flat r t A) : F r t A = F r t positive := by
  have check : (List.range 12).all (fun k =>
      (List.range (start (k+6))).all (fun t =>
        test (k+6) (pattern (k+6) false) (fun p => p == seed (k+6) false t) 0 t root)) = true := by
    native_decide
  have ok := List.all_eq_true.mp check (r-6) (List.mem_range.mpr (by omega))
  rw [show r-6+6=r by omega] at ok
  have h := List.all_eq_true.mp ok t (List.mem_range.mpr u)
  have common (B : Matrix) (g : Flat r t B) : F r t B = 2 * mass r (seed r false t) := by
    obtain ⟨c,e⟩ := flat_colors g
    obtain ⟨p,w,v⟩ := test_ok c [] h
    have ep : p = seed r false t := eq_of_beq w
    rw [ep,List.append_nil] at v
    rw [e,v]; rfl
  exact (common _ s).trans (common _ (positive_flat _ _)).symm

end SAIL.Lawrence.Finite.Long
