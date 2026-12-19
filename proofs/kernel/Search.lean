/- Reference traversal and an optimized traversal that returns its proof. -/
import Columns
set_option autoImplicit false
namespace SAIL.Lawrence.Finite

structure Report where
  ok : Bool
  top : Nat
  left : Nat
  right : Nat
  deriving Repr, DecidableEq, BEq

def zero : Report := ⟨true,0,0,0⟩
def plus (a b : Report) : Report :=
  ⟨a.ok && b.ok, a.top+b.top,a.left+b.left,a.right+b.right⟩

def grade (c : Case) (k : Kind) (n : Nat) : Report :=
  match k with
  | .flat => ⟨n == c.high,1,0,0⟩
  | .first => ⟨n == c.low,0,1,0⟩
  | .second => ⟨n == c.low,0,0,1⟩
  | .other => ⟨decide (n < c.low),0,0,0⟩

def collect (F : Gap → Report) : List Gap → Report
  | [] => zero
  | h::l => plus (F h) (collect F l)

def walk (c : Case) : Nat → (List Gap → Report) → Report
  | 0,F => F []
  | u+1,F => collect (fun h => walk c u (fun hs => F (h::hs))) (cols c (c.t-(u+1)))

def route (c : Case) : Nat → Kind → List Gap → Kind
  | _,k,[] => k
  | j,k,h::hs => route c (j+1) (combine k (mark c j (cells h))) hs

/-- No bounds, state cache, profile compression or pruning in this definition. -/
def census (c : Case) : Report :=
  walk c c.t (fun hs => grade c (route c 0 .flat hs) (value c.r hs initial))

def target (c : Case) : Report :=
  let m := 2^(c.t-2)
  ⟨true,m,m,m⟩

def Legal (c : Case) : Nat → List Gap → Prop
  | 0,hs => hs = []
  | u+1,hs => ∃ h l, hs = h::l ∧ h ∈ cols c (c.t-(u+1)) ∧ Legal c u l

theorem len_legal (c : Case) (u : Nat) (l : List Gap) (e : Legal c u l) : l.length = u := by
  induction u generalizing l with
  | zero => rw [Legal] at e; rw [e]; rfl
  | succ u ih =>
    obtain ⟨h,l,rfl,_,a⟩ := e
    exact congrArg Nat.succ (ih l a)

theorem collect_congr (F G : Gap → Report) (hs : List Gap) (e : ∀ h ∈ hs, F h = G h) :
    collect F hs = collect G hs := by
  induction hs with
  | nil => rfl
  | cons h l ih =>
    rw [collect,collect,e h (by simp),ih (fun _ a => e _ (by simp [a]))]

theorem walk_congr (c : Case) (u : Nat) (F G : List Gap → Report)
    (e : ∀ hs, hs.length = u → F hs = G hs) : walk c u F = walk c u G := by
  induction u generalizing F G with
  | zero => exact e [] rfl
  | succ u ih =>
    rw [walk,walk]
    apply collect_congr
    intro h _
    exact ih _ _ (fun l el => e (h::l) (by simp [el]))

theorem walk_zero (c : Case) (u : Nat) : walk c u (fun _ => zero) = zero := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [walk]
    simp only [ih]
    induction cols c (c.t-(u+1)) with
    | nil => rfl
    | cons _ _ e => rw [collect,e]; rfl

theorem walk_good (c : Case) (u : Nat) (F : List Gap → Report)
    (ok : (walk c u F).ok = true) (hs : List Gap) (leg : Legal c u hs) : (F hs).ok = true := by
  induction u generalizing hs F with
  | zero => rw [Legal] at leg; subst hs; exact ok
  | succ u ih =>
    obtain ⟨h,l,rfl,a,b⟩ := leg
    rw [walk] at ok
    apply ih (fun xs => F (h::xs)) _ l b
    generalize cols c (c.t-(u+1)) = cs at ok a
    induction cs with
    | nil => contradiction
    | cons y ys e =>
      simp only [collect,plus,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp a with rfl | hy
      · exact ok.1
      exact e ok.2 hy

theorem other_stays (c : Case) (j : Nat) (hs : List Gap) : route c j .other hs = .other := by
  induction hs generalizing j with
  | nil => rfl
  | cons h hs ih =>
    rw [route]; cases mark c j (cells h) <;> exact ih _

abbrev Key := Nat × Kind × Profile

def reference (c : Case) (u : Nat) (k : Kind) (p : Profile) : Report :=
  walk c u (fun l => grade c (route c (c.t-u) k l) (total (value c.r l) p))

def root : Profile := [(initial,1)]

theorem ref_root (c : Case) : reference c c.t .flat root = census c := by
  simp [reference,census,root,total]

theorem ref_step (c : Case) (u : Nat) (hu : u+1 ≤ c.t) (k : Kind) (p : Profile)
    (m : CM c.r) (h : Gap) :
    walk c u (fun l => grade c (route c (c.t-(u+1)) k (h::l)) (total (value c.r (h::l)) p)) =
    reference c u (combine k (mark c (c.t-(u+1)) (cells h))) (expand m u h p []) := by
  unfold reference
  apply walk_congr
  intro hs eq
  rw [route,show c.t-(u+1)+1 = c.t-u by omega]
  have a := expand_total m hs h p []
  rw [eq,total,Nat.add_zero] at a
  rw [a]

theorem skip (c : Case) (u : Nat) (k : Kind) (p : Profile)
    (m : CM c.r) (h : Gap) (e : combine k (mark c (c.t-(u+1)) (cells h)) = .other)
    (no : lossFits m u h p (total (access m (u+1)) p - c.low) = false) :
    walk c u (fun l => grade c (route c (c.t-(u+1)) k (h::l)) (total (value c.r (h::l)) p)) =
      zero := by
  apply Eq.trans _ (walk_zero c u)
  apply walk_congr
  intro hs len
  have rej := miss m hs h p (total (access m (u+1)) p - c.low) (by rw [len]; exact no)
  rw [len] at rej
  have small : total (value c.r (h::hs)) p < c.low := by omega
  rw [route,e,other_stays]
  simp [grade,small,zero]

abbrev Memo (c : Case) :=
  Std.DHashMap Key (fun a => { v : Report // v = reference c a.1 a.2.1 a.2.2 })
abbrev Searcher (c : Case) (u : Nat) :=
  u ≤ c.t → (k : Kind) → (p : Profile) → Memo c →
    {v : Report // v = reference c u k p} × Memo c

/-- The sum is tail recursive. The accumulating proof is erased by compilation. -/
theorem plus_assoc (a b d : Report) : plus (plus a b) d = plus a (plus b d) := by
  simp [plus,Nat.add_assoc,Bool.and_assoc]

def visit {c : Case} (F : Gap → Report)
    (step : (h : Gap) → Memo c → {v : Report // v = F h} × Memo c) :
    (l : List Gap) → (a : Report) → Memo c → {v : Report // v = plus a (collect F l)} × Memo c
  | [], a, mem => (⟨a,by simp [collect,plus,zero]⟩,mem)
  | h::l,a,mem =>
    let (v,m') := step h mem
    let (w,m'') := visit F step l (plus a v.val) m'
    (⟨w.val,by rw [w.property,v.property,plus_assoc,collect]⟩,m'')

def nextSearch (c : Case) (m : CM c.r) (u : Nat) (recur : Searcher c u) :
    Searcher c (u+1) := fun hu k p mem =>
  let key : Key := (u+1,k,p)
  match mem.get? key with
  | some v => (v,mem)
  | none =>
    let j := c.t-(u+1)
    let b := total (access m (u+1)) p - c.low
    let F := fun h => walk c u (fun l => grade c (route c j k (h::l)) (total (value c.r (h::l)) p))
    let step := fun (h : Gap) (s : Memo c) =>
      let newKind := combine k (mark c j (cells h))
      if e : newKind = .other ∧ lossFits m u h p b = false then
        (⟨zero,(skip c u k p m h e.1 e.2).symm⟩ : {v // v = F h}) |> fun v => (v,s)
      else
        let (v,s') := recur (by omega) newKind (expand m u h p []) s
        ((⟨v.val,v.property.trans (ref_step c u hu k p m h).symm⟩ : {v // v = F h}),s')
    let (w,mem') := visit F step (cols c j) zero mem
    let result : {v : Report // v = reference c (u+1) k p} :=
      ⟨w.val,by
        rw [w.property]
        change plus zero (collect F (cols c j)) = collect F (cols c j)
        simp [plus,zero]⟩
    (result,mem'.insert key result)

def search (c : Case) (m : CM c.r) : (u : Nat) → Searcher c u
  | 0 => fun _ k p s => (⟨grade c k (total (fun z => fiveFlag z c.r) p),rfl⟩,s)
  | u+1 => nextSearch c m u (search c m u)

def certified (c : Case) : {v : Report // v = census c} :=
  let m := loadCap c.r c.t
  let res := search c m c.t (Nat.le_refl _) .flat root (Std.DHashMap.emptyWithCapacity 128)
  ⟨res.1.val,res.1.property.trans (ref_root c)⟩

end SAIL.Lawrence.Finite
