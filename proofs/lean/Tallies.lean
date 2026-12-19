/- The finite list below is a specification only. The search never
   materializes it. Its elements are in bijection with active boards. -/
import Matrix
set_option autoImplicit false
namespace SAIL.Lawrence.Finite

def boards (c : Case) : Nat → List (List Gap)
  | 0 => [[]]
  | u+1 => (cols c (c.t-(u+1))).flatMap (fun h => (boards c u).map (h :: ·))

theorem legal_iff (c : Case) (u : Nat) (hs : List Gap) :
    hs ∈ boards c u ↔ Legal c u hs := by
  induction u generalizing hs with
  | zero => simp [boards,Legal]
  | succ u ih =>
    simp only [boards,List.mem_flatMap,List.mem_map,ih,Legal]
    constructor
    · rintro ⟨h,hg,l,hl,rfl⟩; exact ⟨h,l,rfl,hg,hl⟩
    · rintro ⟨h,l,rfl,hg,hl⟩; exact ⟨h,hg,l,hl,rfl⟩

theorem no_duplicates (c : Case) (u : Nat) : (boards c u).Nodup := by
  induction u with
  | zero => simp [boards]
  | succ u ih =>
    rw [boards,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro h _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (by intro a b hn he; exact hn (List.cons.inj he).2) ih
    · apply List.Pairwise.imp _ (unique_cols c _)
      intro a b hn x hx y hy
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hy
      intro he; exact hn (List.cons.inj he).1

def bits (c : Case) : Nat → Nat
  | 0 => 0
  | u+1 => width c (c.t-(u+1)) + bits c u

theorem universe_size (c : Case) (u : Nat) :
    (boards c u).length = 2 ^ bits c u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [boards,bits,Nat.pow_add,← num_cols,← ih]
    induction cols c (c.t-(u+1)) with
    | nil => simp
    | cons x l e =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,e,Nat.succ_mul]
      exact Nat.add_comm _ _

theorem rep_iff (c : Case) (A B : Matrix) :
    seqG (normalize c A) 0 c.t = seqG (normalize c B) 0 c.t ↔ SameBoard A B c.r c.t := by
  have aux (j u : Nat) (len : j+u = c.t) :
      seqG (normalize c A) j u = seqG (normalize c B) j u ↔
      ∀ g, j ≤ g → g < c.t → ∀ i, lo c g ≤ i → i < hi c g → board A i g = board B i g := by
    induction u generalizing j with
    | zero =>
      constructor
      · intro _ g hv hw; omega
      · intro _; rfl
    | succ u ih =>
      rw [seqG,seqG,List.cons.injEq,ih (j+1) (by omega)]
      constructor
      · rintro ⟨e,t⟩ g hj hg i a b
        by_cases eq : g = j
        · subst g
          rw [← norm_bits c A i j a b,← norm_bits c B i j a b]
          unfold board; rw [e]
        · exact t _ (by omega) hg i a b
      · intro h
        refine ⟨?_,fun g hj => h _ (by omega)⟩
        rw [norm_gap,norm_gap]
        apply unique_bits _ j _ _ (encode_col c j _) (encode_col c j _)
        intro i a b
        rw [encode_cells _ _ _ _ a b,encode_cells _ _ _ _ a b]
        exact h j (by omega) (by omega) i a b
  rw [aux 0 _ (by omega)]
  unfold lo hi SameBoard
  constructor
  · intro h i j a b d; exact h j (by omega) (by omega) i (by omega) (by omega)
  · intro h j _ _ i a b; exact h i j (by omega) (by omega) (by omega)

theorem realizes_self (c : Case) (l : List Gap) (mem : l ∈ boards c c.t) :
    seqG (normalize c (realize l)) 0 c.t = l := by
  have leg := (legal_iff _ _ _).mp mem
  let A := realize l
  have e : seqG A 0 c.t = l := full_realize c l leg
  have a : Legal c c.t (seqG A 0 c.t) := by rw [e]; exact leg
  have aux (j u : Nat) (len : j+u = c.t) (ok : Legal c u (seqG A j u)) :
      seqG (normalize c A) j u = seqG A j u := by
    induction u generalizing j with
    | zero => rfl
    | succ u ih =>
      obtain ⟨h,t,p,hg,hz⟩ := ok
      rw [seqG,List.cons.injEq] at p
      rw [← p.1,show c.t-(u+1)=j by omega] at hg
      rw [← p.2] at hz
      rw [seqG,seqG,ih _ (by omega) hz]
      have z : gaps (normalize c A) j = gaps A j := by
        apply unique_bits c j _ _ _ hg
        · exact fun i a b => norm_bits c A i j a b
        · rw [norm_gap]; exact encode_col _ _ _
      rw [z]
  exact (aux 0 _ (by omega) a).trans e

def project (z : Kind) (a : Report) :=
  match z with
  | .flat => a.top
  | .first => a.left
  | .second => a.right
  | .other => 0

theorem walk_count (c : Case) (u : Nat) (F : List Gap → Report)
    (z : Kind) (p : List Gap → Bool)
    (h : ∀ l, project z (F l) = (p l).toNat) :
    project z (walk c u F) = (boards c u).countP p := by
  induction u generalizing F p with
  | zero =>
    rw [walk,boards,h]
    cases hp : p [] <;> simp [hp]
  | succ u ih =>
    rw [walk,boards]
    induction cols c (c.t-(u+1)) with
    | nil => cases z <;> rfl
    | cons x l e =>
      rw [collect,List.flatMap_cons,List.countP_append,List.countP_map,
        ← ih (fun y => F (x::y)) (p ∘ (x :: ·)) (fun y => h (x::y)),← e]
      cases z <;> simp [plus,project]

def tag (c : Case) (l : List Gap) : Kind := route c 0 .flat l

theorem tally (c : Case) (v : Verified c) (z : Kind) (hz : z ≠ .other) :
    (boards c c.t).countP (fun l => tag c l == z) = 2^(c.t-2) := by
  let F := fun l => grade c (tag c l) (value c.r l initial)
  have e := walk_count c c.t F z (fun l => tag c l == z)
    (by intro l; dsimp only [F]; cases z <;> cases tag c l <;> first | rfl | contradiction)
  rw [← e]
  change project z (census c) = _
  rw [v.2.2.2]
  cases z <;> first | rfl | contradiction

theorem inhabited_class (c : Case) (v : Verified c) (z : Kind) (hz : z ≠ .other) :
    ∃ A, family c A = z := by
  have pos : 0 < (boards c c.t).countP (fun l => tag c l == z) := by
    rw [tally c v z hz]; exact Nat.pow_pos (by decide)
  obtain ⟨l,hl,hz⟩ := List.countP_pos_iff.mp pos
  refine ⟨realize l,?_⟩
  rw [family,full_realize _ _ ((legal_iff _ _ _).mp hl)]
  exact eq_of_beq hz

theorem multiplicities (c : Case) (v : Verified c) :
    let U := boards c c.t
    (U.countP (fun l => tag c l == .flat) = 2^(c.t-2)) ∧
    (U.countP (fun l => tag c l == .first || tag c l == .second) = 2 * 2^(c.t-2)) := by
  refine ⟨tally c v .flat (by decide),?_⟩
  have aux (L : List (List Gap)) :
      L.countP (fun l => tag c l == .first || tag c l == .second) =
      L.countP (fun l => tag c l == .first) + L.countP (fun l => tag c l == .second) := by
    induction L with
    | nil => rfl
    | cons h t ih => cases e : tag c h <;> simp [List.countP_cons,e,ih] <;> omega
  rw [aux,tally c v .first (by decide),tally c v .second (by decide)]; omega

end SAIL.Lawrence.Finite
