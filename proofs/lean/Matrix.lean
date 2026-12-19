/- Transport from the complete traversal to arbitrary sign matrices. -/
import Grid
set_option autoImplicit false
namespace SAIL.Lawrence.Finite

def normalize (c : Case) (A : Matrix) : Matrix :=
  fun i => integrate (fun j => encode c j (fun a => board A a j) i)

theorem norm_gap (c : Case) (A : Matrix) (j : Nat) :
    gaps (normalize c A) j = encode c j (fun a => board A a j) := by
  funext i
  exact congrFun (diff_integrate (fun l => encode c l (fun a => board A a l) i)) j

theorem norm_bits (c : Case) (A : Matrix) (i j : Nat) (a : lo c j ≤ i) (b : i < hi c j) :
    board (normalize c A) i j = board A i j := by
  unfold board
  rw [norm_gap]
  exact encode_cells c j _ i a b

theorem norm_count (c : Case) (A : Matrix) :
    count (normalize c A) c.r c.t 2 = count A c.r c.t 2 := by
  apply board_count
  intro i j a b d
  exact norm_bits c A i j (by unfold lo; omega) (by unfold hi; omega)

theorem norm_legal (c : Case) (A : Matrix) (u j : Nat) (e : j+u = c.t) :
    Legal c u (seqG (normalize c A) j u) := by
  induction u generalizing j with
  | zero => rfl
  | succ u ih =>
    rw [seqG]
    refine ⟨_,_,rfl,?_,ih _ (by omega)⟩
    rw [show c.t-(u+1) = j by omega,norm_gap]
    exact encode_col _ _ _

def family (c : Case) (A : Matrix) : Kind :=
  route c 0 .flat (seqG A 0 c.t)

theorem route_norm (c : Case) (A : Matrix) (j u : Nat) (k : Kind) :
    route c j k (seqG (normalize c A) j u) = route c j k (seqG A j u) := by
  induction u generalizing j k with
  | zero => rfl
  | succ u ih =>
    have h : mark c j (cells (gaps (normalize c A) j)) =
        mark c j (cells (gaps A j)) :=
      mark_eq _ _ _ _ (fun i a b => norm_bits c A i j a b)
    rw [seqG,seqG,route,route,h,ih]

/-- Compute the class on the original, unnormalized matrix.
    There is no assumption that the input was a search representative. -/
theorem grade_matrix (c : Case) (good : Verified c) (A : Matrix) :
    (grade c (family c A) (value c.r (seqG (normalize c A) 0 c.t) initial)).ok = true := by
  have ok : (census c).ok = true := by rw [good.2.2.2]; rfl
  have h := walk_good c c.t _ ok _ (norm_legal c A c.t 0 (by omega))
  rw [route_norm] at h
  exact h

def Classified (c : Case) (A : Matrix) : Prop :=
  (count A c.r c.t 2 ≤ 2*c.high) ∧
  (count A c.r c.t 2 = 2*c.high ↔ family c A = .flat) ∧
  (count A c.r c.t 2 = 2*c.low ↔ family c A = .first ∨ family c A = .second) ∧
  (family c A ≠ .flat → count A c.r c.t 2 ≤ 2*c.low) ∧
  (family c A = .other ↔ count A c.r c.t 2 < 2*c.low)

theorem classify (c : Case) (good : Verified c) (A : Matrix) : Classified c A := by
  have h := grade_matrix c good A
  have lt := good.2.1
  unfold Classified
  rw [← norm_count c A,score]
  cases e : family c A <;> simp [e,grade] at h ⊢ <;> omega

/-- Each legal gap sequence also has a matrix realization. -/
def realize (hs : List Gap) : Matrix :=
  fun i => integrate (fun j => (hs[j]?.getD (fun _ => false)) i)

theorem seq_realize (hs : List Gap) (j u : Nat) (len : j+u = hs.length) :
    seqG (realize hs) j u = hs.drop j := by
  induction u generalizing j with
  | zero => simp [show j = hs.length by omega,seqG]
  | succ u ih =>
    have hj : j < hs.length := by omega
    have g : gaps (realize hs) j = hs[j] := by
      funext i
      have e := congrFun (diff_integrate (fun k => (hs[k]?.getD (fun _ => false)) i)) j
      simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using e
    rw [seqG,ih _ (by omega),g]
    exact (List.drop_eq_getElem_cons hj).symm

theorem full_realize (c : Case) (l : List Gap) (leg : Legal c c.t l) :
    seqG (realize l) 0 c.t = l := by
  rw [seq_realize l 0 c.t (by have := len_legal _ _ _ leg; omega),List.drop_zero]

theorem list_unique (c : Case) (j u : Nat) (a b : List Gap)
    (len : j+u = c.t) (ha : Legal c u a) (hb : Legal c u b)
    (eq : ∀ k x y, a[k]? = some x → b[k]? = some y →
      ∀ i, lo c (j+k) ≤ i → i < hi c (j+k) → cells x i = cells y i) : a = b := by
  induction u generalizing j a b with
  | zero => rw [Legal] at ha hb; exact ha.trans hb.symm
  | succ u ih =>
    obtain ⟨x,l,rfl,hx,hl⟩ := ha
    obtain ⟨y,s,rfl,hy,hs⟩ := hb
    rw [show c.t-(u+1) = j by omega] at hx hy
    have head := unique_bits c j x y hx hy (eq 0 x y rfl rfl)
    have tail := ih (j+1) l s (by omega) hl hs (by
      intro k d f p q
      rw [show j+1+k=j+(k+1) by omega]
      exact eq (k+1) d f p q)
    rw [head,tail]

end SAIL.Lawrence.Finite
