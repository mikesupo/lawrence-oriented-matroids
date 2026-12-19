/- Sign changes and the score defined on abstract circuit families. -/
import UniformOM
set_option autoImplicit false
namespace SAIL.Lawrence.OM

def switch (s : Mask) (v : Vec) : Vec := fun j => (v j).map (fun a => a ^^ s j)
def reorient (s : Mask) (C : Family) : Family := fun v => C (switch s v)
def flags (v : Vec) (a : Bool) : Mask := fun j => decide (v j = some a)
def Balanced (C : Family) (t k : Nat) :=
  ∀ v, C v → ∀ a, k < weight (flags v a) (t+1)

noncomputable def score (C : Family) (t k : Nat) : Nat := by
  classical
  exact cube (t+1) (fun s => if Balanced (reorient s C) t k then 1 else 0)

variable {A : Matrix} {r t k : Nat} {v : Vec} {x : Seq} {l : Labels}

theorem switch_twice (s : Mask) (v : Vec) : switch s (switch s v) = v := by
  funext j
  simp only [switch]
  cases v j <;> simp

theorem switch_circuit (s : Mask) (h : circuits A r t v) :
    circuits (twist A s) r t (switch s v) := by
  obtain ⟨x,p,b,g⟩ := path_iff.mp h
  let y : Seq := fun i => ((x i).1,(x i).2 ^^ s (x i).1)
  have eq (i j : Nat) : shade (twist A s) i (y j) = shade A i (x j) := by
    simp [shade,twist,y,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  refine path_iff.mpr ⟨y,?_,b,?_⟩
  · intro i hi
    rw [eq,eq]
    exact p i hi
  intro j a
  have step : switch s v j = some a ↔ v j = some (a ^^ s j) := by
    unfold switch
    cases v j with
    | none => simp
    | some u => cases u <;> cases s j <;> cases a <;> decide
  rw [step,g]
  constructor <;> rintro ⟨i,hi,l,c⟩ <;> refine ⟨i,hi,l,?_⟩
  · simp [y,l,c]
  · change (x i).1 = j at l
    simp only [y,l] at c
    rw [← c]; simp

theorem switch_family (A : Matrix) (r t : Nat) (s : Mask) :
    reorient s (circuits A r t) = circuits (twist A s) r t := by
  funext v
  apply propext
  constructor
  · intro h
    have a := switch_circuit s (show circuits A r t (switch s v) from h)
    rwa [switch_twice] at a
  · intro h
    have a := switch_circuit s h
    have e : twist (twist A s) s = A := by funext i j; simp [twist]
    rw [e] at a
    exact a

theorem gap (f : Mask) {a b : Nat} (ab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → f j ≠ true) : weight f b = weight f a := by
  induction b with
  | zero => have e : a = 0 := by omega
            rw [e]
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]
    have ne := h b (by omega) (by omega)
    rw [weight,ih (by omega) (fun j u v => h j u (by omega))]
    simp [Bool.eq_false_iff.mpr ne]

/-- Count exactly the marked labels by restricting to their sorted support. -/
theorem sparse (l : Labels) (f : Mask) (p : Support l r t)
    (h : ∀ j, j ≤ t → f j = true → ∃ i, i ≤ r ∧ l i = j) :
    weight f (t+1) = weight (fun i => f (l i)) (r+1) := by
  induction r generalizing t with
  | zero =>
    have b := p.2
    rw [gap f (a:=l 0+1) (by omega) (by
      intro j u v a
      obtain ⟨i,hi,e⟩ := h j (by omega) a
      have z : i = 0 := by omega
      rw [z] at e; omega)]
    rw [weight,gap f (a:=0) (by omega) (by
      intro j u v a
      obtain ⟨i,hi,e⟩ := h j (by omega) a
      have z : i = 0 := by omega
      rw [z] at e; omega)]
    rfl
  | succ r ih =>
    have b := p.2
    have lt := p.1 r (by omega)
    have early : Support l r (l (r+1)-1) := ⟨fun i hi => p.1 i (by omega),by omega⟩
    have low := ih early (by
      intro j u hj
      obtain ⟨i,hi,e⟩ := h j (by omega) hj
      by_cases eq : i = r+1
      · subst i; omega
      exact ⟨i,by omega,e⟩)
    rw [show l (r+1)-1+1=l (r+1) by omega] at low
    rw [gap f (a:=l (r+1)+1) (by omega) (by
      intro j u v a
      obtain ⟨i,hi,e⟩ := h j (by omega) a
      have := label_le l p.1 hi (Nat.le_refl _); omega)]
    rw [weight,low,weight.eq_2 _ (r+1)]

theorem flag_count (h : Support l r t) (b a : Bool) (g : Graph r (word A r l b) v) :
    weight (flags v a) (t+1) =
      weight (fun i => sign A l r i ^^ (b ^^ (!a))) (r+1) := by
  rw [sparse l _ h (by
    intro j _ e
    obtain ⟨i,hi,l,_⟩ := (g j a).mp (of_decide_eq_true e)
    exact ⟨i,hi,l⟩)]
  apply weight_congr
  intro i hi
  have e := g.atPos (Nat.le_of_lt_succ hi)
  simp only [word] at e
  unfold flags
  rw [e]
  cases sign A l r i <;> cases a <;> cases b <;> decide

theorem balanced_iff (A : Matrix) (r t k : Nat) :
    Balanced (circuits A r t) t k ↔ Neighborly A r t k := by
  constructor
  · intro h l p b
    obtain ⟨v,u,g⟩ := support_realized A p b
    have q := h v u true
    rw [flag_count p b true g] at q
    simpa using q
  · rintro h v ⟨l,p,b,g⟩ a
    rw [flag_count p b a g]
    exact h l p _

theorem qualifying_iff (A : Matrix) (r t k : Nat) (s : Mask) :
    Balanced (reorient s (lawrence A r t).circuits) t k ↔ Neighborly (twist A s) r t k := by
  change Balanced (reorient s (circuits A r t)) t k ↔ _
  rw [switch_family,balanced_iff]

theorem abstract_score (A : Matrix) (r t k : Nat) :
    score (lawrence A r t).circuits t k = count A r t k := by
  classical
  unfold score count
  apply congrArg (cube (t+1))
  funext s
  simp only [qualifying_iff]

#print axioms switch_family
#print axioms balanced_iff
#print axioms qualifying_iff
#print axioms abstract_score
end SAIL.Lawrence.OM
