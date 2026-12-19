/- Reflection of both axes preserves the exact count. -/
import Endpoint
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long

def turn (r t : Nat) (A : Matrix) : Matrix := fun i j => A (r-1-i) (t-j)
def rev (t : Nat) (f : Mask) : Mask := fun i => f (t-i)
def front (a : Bool) (f : Mask) : Mask
 | 0 => a
 | i+1 => f i

theorem front_put (a b : Bool) (f : Mask) (n : Nat) :
    front a (put f n b) = put (front a f) (n+1) b := by
  funext i
  cases i <;> simp [front,put]

theorem cube_front (n : Nat) (W : Mask → Nat) :
    cube (n+1) W = cube n (fun f => W (front false f) + W (front true f)) := by
  induction n generalizing W with
  | zero =>
    have e (b : Bool) : put (fun _ => false) 0 b = front b (fun _ => false) := by
      funext i; cases i <;> simp [put,front]
    simp only [cube,e]
  | succ n ih =>
    rw [cube,ih,cube.eq_2 (fun f => W (front false f) + W (front true f))]
    apply congrArg (cube n); funext f
    simp only [front_put]; omega

theorem cube_turn (t : Nat) (W : Mask → Nat) (loc : Local (t+1) W) :
    cube (t+1) (fun f => W (rev t f)) = cube (t+1) W := by
  induction t generalizing W with
  | zero =>
    apply congrArg (cube 1); funext f; apply loc
    intro i hi; have : i = 0 := by omega
    simp [rev,this]
  | succ t ih =>
    rw [cube,cube_front (t+1) W,← ih (fun f => W (front false f) + W (front true f))]
    · apply congrArg (cube (t+1)); funext f
      have h (a : Bool) : W (rev (t+1) (put f (t+1) a)) = W (front a (rev t f)) := by
        apply loc; intro i hi
        cases i with
        | zero => simp [rev,put,front]
        | succ i => simp [rev,put,front,show t-i ≠ t+1 by omega]
      rw [h,h]
    · intro f g eq
      have e (a : Bool) : W (front a f) = W (front a g) := by
        apply loc; intro i hi; cases i
        · rfl
        · exact eq _ (by omega)
      dsimp only; rw [e,e]

theorem weight_shift (f : Mask) (n : Nat) :
    weight f (n+1) = (f 0).toNat + weight (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [weight,ih,weight.eq_2 (fun i => f (i+1)),Nat.add_assoc]

theorem weight_turn (t : Nat) (f : Mask) : weight (rev t f) (t+1) = weight f (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [weight_shift, weight.eq_2 f (t+1)]
    rw [show (fun i => rev (t+1) f (i+1)) = rev t f by funext i; simp [rev]]
    change (f (t+1)).toNat + weight (rev t f) (t+1) = _
    rw [ih,Nat.add_comm]

theorem reflected_hit (A : Matrix) (r t : Nat) :
    r ≤ scan (turn r t A) t ↔ r ≤ scan A t := by
  have trans (A B : Matrix) (eq : ∀ i j, i < r → j ≤ t → B i j = A (r-1-i) (t-j))
      (h : r ≤ scan A t) : r ≤ scan B t := by
    obtain ⟨x,s,c⟩ := (scan_iff A r t).mp h
    let y : Labels := fun i => t - x (r-i)
    have bound (i : Nat) : x (r-i) ≤ t := Nat.le_trans (label_le x s.1 (Nat.sub_le _ _) (Nat.le_refl _)) s.2
    have step (i : Nat) (hi : i < r) : x (r-(i+1)) < x (r-i) := by
      have e := s.1 (r-(i+1)) (by omega)
      rwa [show r-(i+1)+1=r-i by omega] at e
    apply (scan_iff B r t).mpr
    refine ⟨y,⟨fun i hi => ?_,Nat.sub_le _ _⟩,fun i hi => ?_⟩
    · have := step i hi; have := bound i; unfold y; omega
    · rw [eq _ _ hi (Nat.sub_le _ _),eq _ _ hi (Nat.sub_le _ _)]
      rw [Nat.sub_sub_self (bound i),Nat.sub_sub_self (bound (i+1))]
      have e := c (r-1-i) (by omega)
      rw [show r-1-i+1=r-i by omega,show r-1-i=r-(i+1) by omega] at e
      rw [show r-1-i=r-(i+1) by omega]
      exact Ne.symm e
  exact ⟨trans _ _ (by intro i j hi hj; unfold turn; rw [Nat.sub_sub_self (by omega),Nat.sub_sub_self hj]),
    trans _ _ (fun _ _ _ _ => rfl)⟩

theorem neighbor_turn (r t : Nat) (A : Matrix) :
    Neighborly (turn r t A) r t 2 ↔ Neighborly A r t 2 := by
  rw [neighborly_iff,neighborly_iff]
  constructor
  · intro h f hf
    have w := h (rev t f) (by rwa [weight_turn])
    exact Nat.lt_of_not_ge (fun bad => Nat.not_le_of_lt w ((reflected_hit (twist A f) r t).mpr bad))
  · intro h f hf
    have w := h (rev t f) (by rwa [weight_turn])
    have e : run (turn r t A) t f = run (turn r t A) t (rev t (rev t f)) :=
      run_congr _ _ _ _ (by intro i hi; simp [rev,Nat.sub_sub_self hi])
    change run _ t f < r
    rw [e]
    exact Nat.lt_of_not_ge (fun bad => Nat.not_le_of_lt w ((reflected_hit (twist A (rev t f)) r t).mp bad))

theorem F_turn (r t : Nat) (A : Matrix) : F r t (turn r t A) = F r t A := by
  classical
  let W : Mask → Nat := fun f => if Neighborly (twist (turn r t A) f) r t 2 then 1 else 0
  have loc : Local (t+1) W := by
    intro f g e
    have hg : Agree (twist (turn r t A) f) (twist (turn r t A) g) r t := by
      intro j i h
      simp only [gaps,twist,e j (by have := h.1; omega),e (j+1) (by have := h.1; omega)]
    simp only [W,active_criterion hg]
  unfold F count
  change cube (t+1) W = _
  rw [← cube_turn t W loc]
  apply congrArg (cube (t+1)); funext f
  have h : twist (turn r t A) (rev t f) = turn r t (twist A f) := rfl
  simp only [W,h,neighbor_turn]

end SAIL.Lawrence.Finite.Long
