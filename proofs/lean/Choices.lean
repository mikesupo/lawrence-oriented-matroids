/- Arbitrary finite permutations act bijectively on the cube of masks. -/
import Signed
set_option autoImplicit false
namespace SAIL.Lawrence.Finite.Long.Signed

variable {t : Nat}
def Bounded (n : Nat) (f : Mask) := ∀ i, n ≤ i → f i = false

def words : Nat → List Mask
  | 0 => [off]
  | n+1 => (words n).map (fun f => put f n false) ++ (words n).map (fun f => put f n true)

theorem mem_words (n : Nat) (f : Mask) : f ∈ words n ↔ Bounded n f := by
  induction n generalizing f with
  | zero =>
    simp only [words,List.mem_singleton,Bounded,off,Nat.zero_le,forall_const]
    exact ⟨fun e i => congrFun e i,fun e => funext e⟩
  | succ n ih =>
    rw [words,List.mem_append,List.mem_map,List.mem_map]
    constructor
    · rintro (⟨q,w,rfl⟩ | ⟨q,w,rfl⟩) <;> intro i hi <;>
        simp only [put,if_neg (show i ≠ n by omega)] <;> exact (ih q).mp w i (by omega)
    · intro h
      let g := put f n false
      have m : g ∈ words n := by
        apply (ih _).mpr
        intro i hi
        by_cases e : i = n
        · simp [g,put,e]
        · simp [g,put,e,h i (by omega)]
      have eq : put g n (f n) = f := by
        funext i; by_cases e : i = n <;> simp [g,put,e]
      cases c : f n
      · left; rw [c] at eq; exact ⟨g,m,eq⟩
      · right; rw [c] at eq; exact ⟨g,m,eq⟩

theorem map_no {α β : Type} {l : List α} (no : l.Nodup) (f : α → β)
    (inj : ∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) : (l.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun hx hy ne e => ne (inj _ hx _ hy e)) no

theorem no_words (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have step (b : Bool) : ((words n).map (fun f => put f n b)).Nodup := by
      apply map_no ih
      intro x hx y hy e
      funext i
      by_cases k : i = n
      · rw [(mem_words _ _).mp hx i (by omega),(mem_words _ _).mp hy i (by omega)]
      · simpa [put,k] using congrFun e i
    rw [words,List.Nodup,List.pairwise_append]
    refine ⟨step false,step true,?_⟩
    intro x hx y hy e
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hy
    simpa [put] using congrFun e n

theorem count_by_injection {α β : Type} (l : List α) (m : List β) (p : α → Bool) (q : β → Bool)
    (f : α → β) (no : l.Nodup)
    (inj : ∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y)
    (pres : ∀ x, x ∈ l → p x = true → f x ∈ m ∧ q (f x) = true) :
    l.countP p ≤ m.countP q := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,← List.length_map (f:=f)]
  apply lower_length
  · exact map_no (List.Pairwise.filter _ no) f (fun x a y b =>
      inj x (List.mem_filter.mp a).1 y (List.mem_filter.mp b).1)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr (pres x a b)

theorem weight_list (n : Nat) (f : Mask) : weight f n = (List.range n).countP f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight,ih,List.range_succ,List.countP_append]
    cases h : f n <;> simp [h]

theorem perm_cost (p : Perm t) (f : Mask) :
    weight (fun j => f (p.g j)) (t+1) ≤ weight f (t+1) := by
  rw [weight_list,weight_list]
  apply count_by_injection _ _ _ _ p.g List.nodup_range
  · intro x _ y _ e
    simpa only [p.fg] using congrArg p.f e
  · intro x hx h
    exact ⟨List.mem_range.mpr (Nat.lt_succ_of_le (p.back x (Nat.le_of_lt_succ (List.mem_range.mp hx)))),h⟩

theorem cube_list (n : Nat) (p : Mask → Bool) :
    cube n (fun f => (p f).toNat) = (words n).countP p := by
  induction n generalizing p with
  | zero => change (p off).toNat = [off].countP p; cases h : p off <;> simp [h]
  | succ n ih =>
    rw [cube]
    rw [cube_add,ih,ih,words,List.countP_append,List.countP_map,List.countP_map]
    rfl

def push (p : Perm t) (s f : Mask) : Mask := fun j =>
  if j ≤ t then f (p.g j) ^^ s (p.g j) else false

theorem push_apply (p : Perm t) (s f : Mask) (i : Nat) (hi : i ≤ t) :
    push p s f (p.f i) = (f i ^^ s i) := by simp [push,p.inside i hi,p.gf]

theorem cube_inject (p : Perm t) (s : Mask) (P Q : Mask → Bool)
    (h : ∀ f, P f = true → Q (push p s f) = true) :
    cube (t+1) (fun f => (P f).toNat) ≤ cube (t+1) (fun f => (Q f).toNat) := by
  rw [cube_list,cube_list]
  apply count_by_injection _ _ _ _ (push p s) (no_words _)
  · intro x hx y hy e
    funext i
    by_cases u : i ≤ t
    · have val := congrFun e (p.f i)
      rw [push_apply _ _ _ _ u,push_apply _ _ _ _ u] at val
      simpa using val
    · rw [(mem_words _ _).mp hx i (by omega),(mem_words _ _).mp hy i (by omega)]
  · intro x _ hx
    refine ⟨(mem_words _ _).mpr ?_,h x hx⟩
    intro i hi
    simp [push,show ¬i ≤ t by omega]

end SAIL.Lawrence.Finite.Long.Signed
