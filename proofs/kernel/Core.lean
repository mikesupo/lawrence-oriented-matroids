/-
S.A.I.L. Research • Michael S. Moniz • Finite search
Every value in this file counts difference words. Multiply by two to
recover labeled reorientations. No C++ data enter the search.
-/
import SAIL_Roudneff_Foundation_v0_1
set_option autoImplicit false
namespace SAIL.Lawrence.Finite

deriving instance Hashable for Five

def initial : Five := ⟨0,0,0,0,0⟩

def value (r : Nat) : List Gap → Five → Nat
  | [], z => fiveFlag z r
  | h::hs, z => value r hs (child z h false) + value r hs (child z h true)

def seqG (A : Matrix) (j : Nat) : Nat → List Gap
  | 0 => []
  | u+1 => gaps A j :: seqG A (j+1) u

theorem eval_prefix (A : Matrix) (r j u : Nat) :
    cube j (fun q => value r (seqG A j u) (five (input A q) j)) =
    cube (j+u) (firstTest A r (j+u)) := by
  induction u generalizing j with
  | zero => rfl
  | succ u ih =>
    rw [show j + (u+1) = j+1+u by omega,← ih (j+1),cube.eq_2]
    apply congrArg (cube j)
    funext q
    rw [seqG,value,append_child,append_child]

theorem score (A : Matrix) (r t : Nat) :
    count A r t 2 = 2 * value r (seqG A 0 t) initial := by
  have e := eval_prefix A r 0 t
  rw [Nat.zero_add] at e
  rw [count_five,← e]; rfl

/-- One less than the minimum reachable row suffices for all low rows. -/
def trim (r u : Nat) (z : Five) : Five :=
  let cut := r - (u+1)
  ⟨max cut z.a,max cut z.b,max cut z.c,max cut z.d,max cut z.e⟩

theorem trim_live (r u : Nat) (z : Five) :
    fiveFlag (trim r u z) r = fiveFlag z r := by
  simp only [fiveFlag,trim]
  split <;> split <;> first | rfl | omega

theorem trim_inc (r u x : Nat) (b : Mask) :
    max (r-(u+1)) (max (r-(u+2)) x + (b (max (r-(u+2)) x)).toNat) =
    max (r-(u+1)) (x + (b x).toNat) := by
  by_cases h : r-(u+2) ≤ x
  · rw [Nat.max_eq_right h]
  cases b (max (r-(u+2)) x) <;> cases b x <;> simp <;> omega

theorem clip_max (k x y : Nat) : max k (max x y) = max (max k x) (max k y) := by omega

theorem trim_step (r u : Nat) (z : Five) (h : Gap) (b : Bool) :
    trim r u (child (trim r (u+1) z) h b) = trim r u (child z h b) := by
  let f : Mask := fun i => h i ^^ b
  let g : Mask := fun i => !(h i ^^ b)
  have a := trim_inc r u z.a f
  have a' := trim_inc r u z.a g
  have c := trim_inc r u z.c f
  have d := trim_inc r u z.d f
  have d' := trim_inc r u z.d g
  have e' := trim_inc r u z.e g
  have y := trim_inc r u z.b f
  have y' := trim_inc r u z.b g
  dsimp only [f,g] at *
  simp only [trim,child,fiveStep]
  rw [clip_max (r-(u+1)) (_+_) (_+_),clip_max (r-(u+1)) (_+_) (_+_),
      clip_max (r-(u+1)) (_+_) (_+_),a,a',c,d,d',e',y,y']
  simp only [← clip_max]

theorem trim_value (r : Nat) (hs : List Gap) (z : Five) :
    value r hs (trim r hs.length z) = value r hs z := by
  induction hs generalizing z with
  | nil => exact trim_live _ _ _
  | cons h hs ih =>
    rw [value,value,List.length_cons, ← ih (child _ _ false),← ih (child _ _ true),
        trim_step,trim_step,ih,ih]

def advanceZ (r u : Nat) (z : Five) (h : Gap) (b : Bool) :=
  trim r u (child z h b)

theorem val_step (r : Nat) (hs : List Gap) (z : Five) (h : Gap) :
    value r (h::hs) z = value r hs (advanceZ r hs.length z h false) +
                          value r hs (advanceZ r hs.length z h true) := by
  simp only [value,advanceZ,trim_value]

theorem lost (r : Nat) (hs : List Gap) (z : Five) (d : fiveFlag z r = 0) :
    value r hs z = 0 := by
  induction hs generalizing z with
  | nil => exact d
  | cons h hs ih => rw [value,ih _ (dead_child _ _ _ _ d),ih _ (dead_child _ _ _ _ d)]

abbrev Profile := List (Five × Nat)
def total (f : Five → Nat) : Profile → Nat
  | [] => 0
  | (z,m)::p => m*f z + total f p

def before (z w : Five) : Bool :=
  if z.c != w.c then z.c < w.c else
  if z.e != w.e then z.e < w.e else
  if z.b != w.b then z.b < w.b else
  if z.d != w.d then z.d < w.d else z.a < w.a

def join (z : Five) (m : Nat) : Profile → Profile
  | [] => [(z,m)]
  | (y,k)::p =>
    if z == y then (y,k+m)::p
    else if before z y then (z,m)::(y,k)::p else (y,k)::join z m p

theorem total_join (f : Five → Nat) (z : Five) (m : Nat) (p : Profile) :
    total f (join z m p) = m*f z + total f p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨y,k⟩ := a
    rw [join]
    split
    next h => have e : z = y := by exact of_decide_eq_true h
              subst y; simp only [total,Nat.add_mul]; omega
    next => split <;> simp only [total,ih] <;> omega

/-- An upper bound that may choose different future columns for different
    states, with one shared column for both branches at each split. -/
def cap (r : Nat) : Nat → Five → Nat
  | 0, z => fiveFlag z r
  | u+1,z => if fiveFlag z r = 0 then 0 else
    best (fun h => cap r u (advanceZ r u z h false) + cap r u (advanceZ r u z h true))
      (assignments (rows z))

theorem cap_dead (r u : Nat) (z : Five) (d : fiveFlag z r = 0) :
    cap r u z = 0 := by cases u <;> simp [cap,d]

theorem cap_split (r u : Nat) (z : Five) (h : Gap) :
    cap r u (advanceZ r u z h false) + cap r u (advanceZ r u z h true) ≤ cap r (u+1) z := by
  rw [cap.eq_2]
  split
  next d =>
    have dead (b : Bool) : fiveFlag (advanceZ r u z h b) r = 0 := by
      rw [advanceZ,trim_live,dead_child _ _ _ _ d]
    rw [cap_dead _ _ _ (dead false),cap_dead _ _ _ (dead true)]
    exact Nat.le_refl _
  next =>
    obtain ⟨g,hg,e⟩ := covers (rows z) h
    have a (b : Bool) : advanceZ r u z h b = advanceZ r u z g b := by
      rw [advanceZ,advanceZ,child_eq z g h e b]
    rw [a false,a true]
    exact best_lead (fun w => cap r u (advanceZ r u z w false) +
      cap r u (advanceZ r u z w true)) g _ hg

theorem cap_valid (r : Nat) (hs : List Gap) (z : Five) :
    value r hs z ≤ cap r hs.length z := by
  induction hs generalizing z with
  | nil => exact Nat.le_refl _
  | cons h hs ih =>
    rw [val_step]
    exact Nat.le_trans (Nat.add_le_add (ih _) (ih _)) (cap_split _ _ _ _)

abbrev CM (r : Nat) :=
  Std.DHashMap (Nat × Five) (fun a => { v : Nat // v = cap r a.1 a.2 })

def access {r : Nat} (c : CM r) (u : Nat) (z : Five) : Nat :=
  match c.get? (u,z) with
  | some v => v.val
  | none => cap r u z

theorem access_eq {r : Nat} (c : CM r) (u : Nat) (z : Five) :
    access c u z = cap r u z := by
  unfold access
  split
  next v _ => exact v.property
  next => rfl

/-- The type of each memo entry enforces its exact recurrence, even in
    the presence of collisions. A miss always has a mathematical fallback. -/
def fillStep (r u : Nat) (recFn : Five → CM r → CM r) (z : Five) (c : CM r) : CM r :=
    if c.contains (u+1,z) then c else
    if e : fiveFlag z r = 0 then c.insert (u+1,z) ⟨0,(cap_dead r _ _ e).symm⟩
    else
      let cols := assignments (rows z)
      let c' := cols.foldl (fun acc h =>
        let tmp := recFn (advanceZ r u z h false) acc
        recFn (advanceZ r u z h true) tmp) c
      let v := best (fun h => access c' u (advanceZ r u z h false) +
                              access c' u (advanceZ r u z h true)) cols
      c'.insert (u+1,z) ⟨v,by
        change v = cap r (u+1) z
        simp only [v,cols,access_eq,cap.eq_2,if_neg e]⟩

def fill (r : Nat) : Nat → Five → CM r → CM r
  | 0 => fun z c => c.insert (0,z) ⟨fiveFlag z r,rfl⟩
  | u+1 => fillStep r u (fill r u)

def loadCap (r t : Nat) := fill r t initial (Std.DHashMap.emptyWithCapacity 2048)

def keep {r : Nat} (c : CM r) (u : Nat) (z : Five) (m : Nat) (p : Profile) :=
  if access c u z = 0 then p else join z m p

theorem keep_total {r : Nat} (c : CM r) (hs : List Gap) (z : Five) (m : Nat) (p : Profile) :
    total (value r hs) (keep c hs.length z m p) =
    m * value r hs z + total (value r hs) p := by
  unfold keep
  split
  next h =>
    rw [access_eq] at h
    have := cap_valid r hs z
    simp [show value r hs z = 0 by omega]
  next => exact total_join _ _ _ _

def expand {r : Nat} (c : CM r) (u : Nat) (h : Gap) : Profile → Profile → Profile
  | [],acc => acc
  | (z,m)::p,acc =>
    let x := keep c u (advanceZ r u z h false) m acc
    expand c u h p (keep c u (advanceZ r u z h true) m x)

theorem expand_total {r : Nat} (c : CM r) (hs : List Gap) (h : Gap) (p acc : Profile) :
    total (value r hs) (expand c hs.length h p acc) =
    total (value r (h::hs)) p + total (value r hs) acc := by
  induction p generalizing acc with
  | nil => simp [expand,total]
  | cons a p ih =>
    obtain ⟨z,m⟩ := a
    rw [expand,ih,keep_total,keep_total,total,val_step,Nat.mul_add]
    omega

/-- Early exit is permitted only when accumulated loss exceeds slack. -/
def lossFits {r : Nat} (c : CM r) (u : Nat) (h : Gap) : Profile → Nat → Bool
  | [],_ => true
  | (z,m)::p,b =>
    let gain := access c u (advanceZ r u z h false) + access c u (advanceZ r u z h true)
    let loss := m * (access c (u+1) z - gain)
    if b < loss then false else lossFits c u h p (b-loss)

theorem miss {r : Nat} (c : CM r) (hs : List Gap) (h : Gap) (p : Profile) (b : Nat)
    (e : lossFits c hs.length h p b = false) :
    total (value r (h::hs)) p + b < total (access c (hs.length+1)) p := by
  induction p generalizing b with
  | nil => contradiction
  | cons a p ih =>
    obtain ⟨z,m⟩ := a
    have tail : total (value r (h::hs)) p ≤ total (access c (hs.length+1)) p := by
      clear ih e
      induction p with
      | nil => exact Nat.le_refl _
      | cons x p hp =>
        rw [total,total,access_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (cap_valid _ _ _)) hp
    have H := cap_split r hs.length z h
    have le : value r (h::hs) z ≤ cap r hs.length (advanceZ r hs.length z h false) +
        cap r hs.length (advanceZ r hs.length z h true) := by
      rw [val_step]; exact Nat.add_le_add (cap_valid _ _ _) (cap_valid _ _ _)
    have loss := Nat.mul_le_mul_left m le
    have parent := Nat.mul_le_mul_left m H
    rw [total,total,access_eq]
    rw [lossFits] at e
    simp only [access_eq,Nat.mul_sub] at e
    split at e
    next => omega
    next => have := ih _ e
            omega

end SAIL.Lawrence.Finite
