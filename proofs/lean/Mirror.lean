/- Reflection of any initial interval of labels and the induced
   permutation of a support. Full reversal also reflects the rows. -/
import Ordered
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long.Signed

variable {r t : Nat} {A B : Matrix} {x : Labels}

def mirror (k i : Nat) : Nat := if i < k then k-1-i else i

theorem twice (k i : Nat) : mirror k (mirror k i) = i := by
  unfold mirror; split <;> first | omega | (split <;> omega)

def reflection (m k : Nat) (a : k ≤ m+1) : Perm m :=
  ⟨mirror k,mirror k,twice k,twice k,
   fun i b => by unfold mirror; split <;> omega,fun i b => by unfold mirror; split <;> omega⟩

theorem split_support (hx : Support x r t) (k : Nat) :
    ∃ v, v ≤ r+1 ∧ ∀ i, i ≤ r → (x i < k ↔ i < v) := by
  induction r with
  | zero =>
    by_cases c : x 0 < k
    · exact ⟨1,by omega,by intro i h; have : i = 0 := (by omega); simp [this,c]⟩
    · exact ⟨0,by omega,by intro i h; have : i = 0 := (by omega); simp [this,c]⟩
  | succ r ih =>
    by_cases c : x (r+1) < k
    · refine ⟨r+2,by omega,?_⟩
      intro i h
      have := label_le x hx.1 h (Nat.le_refl _)
      omega
    · obtain ⟨v,a,e⟩ := ih ⟨fun i hi => hx.1 i (by omega),within hx r (by omega)⟩
      refine ⟨v,by omega,?_⟩
      intro i h
      by_cases u : i = r+1
      · subst i; omega
      · exact e i (by omega)

def reflected (x : Labels) (k v i : Nat) := mirror k (x (mirror v i))

theorem reflect_support (hx : Support x r t) {k v : Nat} (a : k ≤ t+1) (u : v ≤ r+1)
    (part : ∀ i, i ≤ r → (x i < k ↔ i < v)) : Support (reflected x k v) r t := by
  constructor
  · intro i b
    by_cases d : i+1 < v
    · have l : v-1-(i+1) < v-1-i := by omega
      have st := spaced hx (v-1-(i+1)) (v-1-i) (by omega) (by omega)
      have low := (part (v-1-i) (by omega)).mpr (by omega)
      have low' := (part (v-1-(i+1)) (by omega)).mpr (by omega)
      simp only [reflected,mirror,if_pos d,if_pos (show i < v by omega),if_pos low,if_pos low']
      omega
    · have late : ¬ x (i+1) < k := fun p => d ((part (i+1) b).mp p)
      by_cases e : i < v
      · have low := (part (v-1-i) (by omega)).mpr (by omega)
        simp only [reflected,mirror,if_pos e,if_neg d,if_pos low,if_neg late]; omega
      · have high : ¬ x i < k := fun p => e ((part i (by omega)).mp p)
        simp only [reflected,mirror,if_neg e,if_neg d,if_neg high,if_neg late]
        exact hx.1 i b
  · exact (reflection t k a).inside _ (within hx _ ((reflection r v u).inside r (by omega)))

theorem match_pos (x : Labels) (k v i : Nat) :
    reflected x k v (mirror v i) = mirror k (x i) := by simp only [reflected,twice]

theorem reverse_maps (A B : Matrix)
    (eq : ∀ i j, i < r → j ≤ t → B i j = A (r-1-i) (t-j)) :
    Maps r (reflection t (t+1) (Nat.le_refl _)) off A B := by
  apply from_cross
  intro x hx
  let y := reflected x (t+1) (r+1)
  have part (i : Nat) (h : i ≤ r) : x i < t+1 ↔ i < r+1 :=
    iff_of_true (Nat.lt_succ_of_le (within hx i h)) (Nat.lt_succ_of_le h)
  have hy : Support y r t := reflect_support hx (Nat.le_refl _) (Nat.le_refl _) part
  refine ⟨y,hy,reflection r (r+1) (Nat.le_refl _),fun i _ => match_pos _ _ _ _,?_⟩
  intro f g e h i hi
  have undo (z : Nat) (a : z ≤ r) : t-y z = x (r-z) ∧ g (y z) = f (x (r-z)) := by
    have w := within hx (r-z) (by omega)
    have m : mirror (r+1) (r-z) = z := by simp [mirror,show r-z < r+1 by omega,Nat.sub_sub_self a]
    have old := e (r-z) (by omega)
    change g (y (mirror (r+1) (r-z))) = _ at old
    rw [m] at old
    have yy : y z = t-x (r-z) := by
      simp [y,reflected,mirror,show z < r+1 by omega,show x (r-z) < t+1 by omega]
    exact ⟨by rw [yy,Nat.sub_sub_self w],by simpa [off] using old⟩
  unfold twist
  rw [eq _ _ hi (within hy _ (by omega)),eq _ _ hi (within hy _ (by omega)),
    (undo i (by omega)).1,(undo i (by omega)).2,(undo (i+1) hi).1,(undo (i+1) hi).2]
  have c := h (r-1-i) (by omega)
  rw [show r-1-i+1=r-i by omega,show r-1-i=r-(i+1) by omega] at c
  rw [show r-1-i=r-(i+1) by omega]
  exact Ne.symm c

theorem reversal (r t : Nat) (A : Matrix) : Iso r t A (turn r t A) := by
  refine ⟨reflection t (t+1) (Nat.le_refl _),off,reverse_maps A _ (fun _ _ _ _ => rfl),?_⟩
  exact reverse_maps (r:=r) (t:=t) _ A (by
    intro i j a b
    unfold turn; rw [Nat.sub_sub_self (by omega),Nat.sub_sub_self b])

#print axioms reversal
end SAIL.Lawrence.Finite.Long.Signed
