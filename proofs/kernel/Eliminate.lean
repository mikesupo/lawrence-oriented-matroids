/-
Elimination in a signed path. If the opposing occurrences occupy
the same position, a difference on either side provides the extra label.
-/
import Paths
set_option autoImplicit false
namespace SAIL.Lawrence.OM
variable {A : Matrix} {r i j k t : Nat} {x y z : Seq} {R : Pt → Prop}

theorem earlier (hx : Path A i x) (hy : Path A i y)
    (e : (x i).1 = (y i).1) (s : (x i).2 ≠ (y i).2)
    (vx : ∀ m, m < i → R (x m)) (vy : ∀ m, m < i → R (y m))
    (d : ∃ m, m < i ∧ (x m).1 ≠ (y m).1) :
    ∃ w, Path A i w ∧ In R i w ∧ (w i).1 < (x i).1 := by
  induction i with
  | zero => obtain ⟨_,h,_⟩ := d; omega
  | succ k ih =>
    obtain ⟨a,b⟩ := hx k (by omega)
    obtain ⟨c,f⟩ := hy k (by omega)
    have opp := other_pair b f (opposite e s A k)
    have u := hx.cut (show k ≤ k+1 by omega)
    have v := hy.cut (show k ≤ k+1 by omega)
    have l : In R k x := fun m h => vx m (by omega)
    have g : In R k y := fun m h => vy m (by omega)
    by_cases lt : (x k).1 < (y k).1
    · obtain ⟨w,p,q,eq⟩ := extend u l (y k) (g k (Nat.le_refl _)) lt opp
      exact ⟨w,p,q,by rw [eq]; omega⟩
    by_cases gt : (y k).1 < (x k).1
    · obtain ⟨w,p,q,eq⟩ := extend v g (x k) (l k (Nat.le_refl _)) gt (Ne.symm opp)
      exact ⟨w,p,q,by rw [eq]; omega⟩
    have eq : (x k).1 = (y k).1 := by omega
    have signNe : (x k).2 ≠ (y k).2 := by
      intro same; exact opp (congrArg (shade A k) (Prod.ext eq same))
    obtain ⟨m,hm,ne⟩ := d
    have mk : m < k := by
      by_cases h : m = k
      · subst m; exact False.elim (ne eq)
      omega
    obtain ⟨w,p,q,low⟩ := ih u v eq signNe (fun m a => l m (by omega))
        (fun m a => g m (by omega)) ⟨m,mk,ne⟩
    rcases binary (c:=shade A k (w k)) opp with h|h
    · obtain ⟨z,run,ok,last⟩ := extend p q (x k) (l k (Nat.le_refl _)) low h
      exact ⟨z,run,ok,by rw [last]; omega⟩
    · obtain ⟨z,run,ok,last⟩ := extend p q (y k) (g k (Nat.le_refl _)) (by omega) h
      exact ⟨z,run,ok,by rw [last]; omega⟩

theorem aligned (hx : Path A r x) (hy : Path A r y) (b : i ≤ r)
    (e : (x i).1 = (y i).1) (s : (x i).2 ≠ (y i).2)
    (vx : ∀ m, m ≤ r → m ≠ i → R (x m)) (vy : ∀ m, m ≤ r → m ≠ i → R (y m))
    (d : ∃ m, m < i ∧ (x m).1 ≠ (y m).1) :
    ∃ w, Path A r w ∧ In R r w := by
  obtain ⟨w,p,q,lo⟩ := earlier (hx.cut b) (hy.cut b) e s (fun m a => vx m (by omega) (by omega))
    (fun m a => vy m (by omega) (by omega)) d
  by_cases u : i = r
  · subst r; exact ⟨w,p,q⟩
  have h : i < r := by omega
  obtain ⟨a,c⟩ := hx i h
  obtain ⟨l,f⟩ := hy i h
  have ne := other_pair (Ne.symm c) (Ne.symm f) (opposite e s A i)
  rcases binary (c:=shade A i (w i)) ne with z|z
  · obtain ⟨v,j,k,_⟩ := join p hx h q (fun m a b => vx m b (by omega)) (by omega) z
    exact ⟨v,j,k⟩
  · obtain ⟨v,j,k,_⟩ := join p hy h q (fun m a b => vy m b (by omega)) (by omega) z
    exact ⟨v,j,k⟩

def flip (t : Nat) (p : Pt) : Pt := (t-p.1,p.2)
def reflect (r t : Nat) (x : Seq) : Seq := fun m => flip t (x (r-m))
def turnRows (r t : Nat) (A : Matrix) : Matrix := fun i j => A (r-1-i) (t-j)

theorem unflip (p : Pt) (h : p.1 ≤ t) : flip t (flip t p) = p :=
  Prod.ext (Nat.sub_sub_self h) rfl

theorem reflected_path (hx : Path A r x) (h : ∀ m, m ≤ r → (x m).1 ≤ t)
    {B : Matrix} (eq : ∀ i j, i < r → j ≤ t → B i j = A (r-1-i) (t-j)) :
    Path B r (reflect r t x) := by
  intro i hi
  have u := hx (r-1-i) (by omega)
  rw [show r-1-i+1 = r-i by omega,show r-1-i=r-(i+1) by omega] at u
  have a := h (r-i) (by omega)
  have b := h (r-(i+1)) (by omega)
  simp only [reflect,flip,shade]
  rw [eq _ _ hi (Nat.sub_le _ _),eq _ _ hi (Nat.sub_le _ _),Nat.sub_sub_self a,
    Nat.sub_sub_self b,show r-1-i=r-(i+1) by omega]
  exact ⟨by omega,Ne.symm u.2⟩

theorem aligned_right (hx : Path A r x) (hy : Path A r y) (b : i ≤ r)
    (e : (x i).1 = (y i).1) (s : (x i).2 ≠ (y i).2)
    (vx : ∀ m, m ≤ r → m ≠ i → R (x m)) (vy : ∀ m, m ≤ r → m ≠ i → R (y m))
    (bx : ∀ m, m ≤ r → (x m).1 ≤ t) (byy : ∀ m, m ≤ r → (y m).1 ≤ t)
    (d : ∃ m, i < m ∧ m ≤ r ∧ (x m).1 ≠ (y m).1) :
    ∃ w, Path A r w ∧ In R r w := by
  let S := fun p : Pt => p.1 ≤ t ∧ R (flip t p)
  let B := turnRows r t A
  have left := reflected_path hx bx (B:=B) (fun _ _ _ _ => rfl)
  have right := reflected_path hy byy (B:=B) (fun _ _ _ _ => rfl)
  have allowed (z : Seq) (vz : ∀ m, m ≤ r → m ≠ i → R (z m))
      (bz : ∀ m, m ≤ r → (z m).1 ≤ t) (m : Nat) (a : m ≤ r) (c : m ≠ r-i) :
      S (reflect r t z m) := by
    refine ⟨Nat.sub_le _ _,?_⟩
    rw [reflect,unflip _ (bz _ (by omega))]
    exact vz _ (by omega) (by omega)
  obtain ⟨m,hm,mr,ne⟩ := d
  have neq : (reflect r t x (r-m)).1 ≠ (reflect r t y (r-m)).1 := by
    simp only [reflect,flip,Nat.sub_sub_self mr]
    have := bx m mr; have := byy m mr; omega
  obtain ⟨w,p,q⟩ := aligned left right (Nat.sub_le r i)
    (by simp only [reflect,flip,Nat.sub_sub_self b,e])
    (by simpa only [reflect,flip,Nat.sub_sub_self b] using s)
    (allowed x vx bx) (allowed y vy byy) ⟨r-m,by omega,neq⟩
  refine ⟨reflect r t w,reflected_path p (fun m h => (q m h).1) ?_,fun m h => (q _ (Nat.sub_le _ _)).2⟩
  intro k l km lm
  unfold B turnRows
  rw [Nat.sub_sub_self (show k ≤ r-1 by omega),Nat.sub_sub_self lm]

/-- Path elimination, with arbitrary permitted signed entries away from e. -/
theorem path_elimination (hx : Path A r x) (hy : Path A r y) (a : i ≤ r) (b : j ≤ r)
    (e : (x i).1 = (y j).1) (s : (x i).2 ≠ (y j).2)
    (vx : ∀ m, m ≤ r → m ≠ i → R (x m)) (vy : ∀ m, m ≤ r → m ≠ j → R (y m))
    (bx : ∀ m, m ≤ r → (x m).1 ≤ t) (byy : ∀ m, m ≤ r → (y m).1 ≤ t)
    (d : ∃ m, m ≤ r ∧ (x m).1 ≠ (y m).1) :
    ∃ w, Path A r w ∧ In R r w := by
  by_cases u : i < j
  · exact unequal hx hy u b e s (fun m h v => vx m v (by omega)) (fun m h => vy m (by omega) (by omega))
  by_cases v : j < i
  · exact unequal hy hx v a e.symm (Ne.symm s) (fun m h v => vy m v (by omega)) (fun m h => vx m (by omega) (by omega))
  have p : j = i := by omega
  subst j
  obtain ⟨m,hm,ne⟩ := d
  by_cases l : m < i
  · exact aligned hx hy a e s vx vy ⟨m,l,ne⟩
  have g : i < m := by
    by_cases h : m = i
    · subst m; exact False.elim (ne e)
    omega
  exact aligned_right hx hy a e s vx vy bx byy ⟨m,g,hm,ne⟩

#print axioms path_elimination
end SAIL.Lawrence.OM
