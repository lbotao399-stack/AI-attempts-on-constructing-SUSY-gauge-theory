import Std

/- Binary cubical cochains on the actual periodic four-grid. The side is
   n+1, including all positive even sides. Positive bonds are indexed by
   their tail. Reversed bonds use the sign on the same undirected bond.
   All cochain arithmetic is over F₂, hence ^^ for addition. -/
set_option autoImplicit false
namespace Torus
abbrev Axis := Fin 4
abbrev Tick (n : Nat) := Fin (n+1)
abbrev X (n : Nat) := Axis → Tick n
abbrev Field (n : Nat) := X n → Bool
abbrev Edge (n : Nat) := Axis → Field n
abbrev Face (n : Nat) := Axis → Axis → Field n
variable {n : Nat}
def put (x : X n) (i : Axis) (t : Tick n) : X n :=
  fun j => if j = i then t else x j
@[simp] theorem atPut (x : X n) (i : Axis) (t : Tick n) : put x i t i = t := by
  simp [put]
@[simp] theorem offPut (x : X n) {i j : Axis} (h : j ≠ i) (t : Tick n) :
    put x i t j = x j := by simp [put,h]
@[simp] theorem samePut (x : X n) (i : Axis) : put x i (x i) = x := by
  funext j; by_cases h : j = i <;> simp [put,h]
@[simp] theorem twice (x : X n) (i : Axis) (t u : Tick n) :
    put (put x i t) i u = put x i u := by
  funext j; by_cases h : j = i <;> simp [put,h]
theorem swap (x : X n) {i j : Axis} (h : i ≠ j) (t u : Tick n) :
    put (put x i t) j u = put (put x j u) i t := by
  funext k; by_cases a : k = i
  · subst k; simp [h]
  · simp [put,a]

def last (t : Tick n) : Bool := decide (t.val = n)
def next (t : Tick n) : Tick n :=
  if h : t.val < n then ⟨t.val + 1, by omega⟩ else 0
def go (i : Axis) (x : X n) : X n := put x i (next (x i))
theorem slide {i j : Axis} (h : i ≠ j) (x : X n) (t : Tick n) :
    go i (put x j t) = put (go i x) j t := by
  simp [go,h,swap x (Ne.symm h) t]
theorem commute (i j : Axis) (x : X n) : go i (go j x) = go j (go i x) := by
  by_cases h : i = j
  · rw [h]
  · simp [go,h,Ne.symm h,swap x h (next (x i))]

def partialSum (f : Tick n → Bool) : Nat → Bool
  | 0 => false
  | k+1 => partialSum f k ^^ (if h : k ≤ n then f ⟨k,by omega⟩ else false)
def total (f : Tick n → Bool) := partialSum f (n+1)
theorem distribution (f g : Tick n → Bool) (k : Nat) :
    partialSum (fun t => f t ^^ g t) k = (partialSum f k ^^ partialSum g k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [partialSum,ih]
    by_cases h : k ≤ n <;> simp [h,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
theorem factor (a : Bool) (f : Tick n → Bool) (k : Nat) :
    partialSum (fun t => a && f t) k = (a && partialSum f k) := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    simp only [partialSum,ih]
    by_cases h : k ≤ n <;> simp [h,Bool.and_xor_distrib_left]
theorem zeros (k : Nat) : partialSum (fun _ : Tick n => false) k = false := by
  simpa using factor false (fun _ : Tick n => false) k
theorem wrapSum (b : Bool) : total (fun t : Tick n => last t && b) = b := by
  have h : ∀ k, k ≤ n → partialSum (fun t : Tick n => last t && b) k = false := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [partialSum,ih (by omega)]
      simp [show k ≤ n by omega,last,show k ≠ n by omega]
  rw [total,partialSum,h n (by omega)]
  simp [last]

theorem telescope (f : Tick n → Bool) (t : Tick n) :
    partialSum (fun u => f (next u) ^^ f u) t.val = (f t ^^ f 0) := by
  obtain ⟨k,hk⟩ := t
  induction k with
  | zero => simp [partialSum,Fin.zero_eta]
  | succ k ih =>
    have hk' : k < n := by omega
    have step : next (n:=n) ⟨k,by omega⟩ = ⟨k+1,hk⟩ := by simp [next,hk']
    simp only [partialSum,dif_pos (show k ≤ n by omega),step,ih (by omega)]
    simp [Bool.xor_left_comm,Bool.xor_assoc,Bool.xor_comm]
theorem roundSum (f : Tick n → Bool) :
    total (fun t => f (next t) ^^ f t) = false := by
  let a : Tick n := ⟨n,by omega⟩
  have h := telescope f a
  have ha : next a = 0 := by simp [a,next]
  simp only [total,partialSum,dif_pos (Nat.le_refl n)]
  change (partialSum _ a.val ^^ (f (next a) ^^ f a)) = false
  rw [h,ha,Bool.xor_comm (f 0),Bool.xor_self]

def D (i : Axis) (f : Field n) : Field n := fun x => f (go i x) ^^ f x
def K (i : Axis) (f : Field n) : Field n :=
  fun x => partialSum (fun t => f (put x i t)) (x i).val
def S (i : Axis) (f : Field n) : Field n :=
  fun x => total (fun t => f (put x i t))

theorem DK (i : Axis) (f : Field n) (x : X n) :
    D i (K i f) x = (f x ^^ (last (x i) && S i f x)) := by
  unfold D K go S total
  simp only [atPut,twice]
  by_cases h : (x i).val < n
  · simp [next,h,partialSum,show (x i).val ≤ n by omega,last,show (x i).val ≠ n by omega,
          Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]
  · have h' : (x i).val = n := by omega
    have e : (⟨n,by omega⟩ : Tick n) = x i := Fin.ext h'.symm
    simp [next,h,h',partialSum,last,e,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem KD (i : Axis) (f : Field n) (x : X n) :
    K i (D i f) x = (f x ^^ f (put x i 0)) := by
  simpa [K,D,go] using telescope (fun t => f (put x i t)) (x i)
theorem SD (i : Axis) (f : Field n) (x : X n) : S i (D i f) x = false := by
  simpa [S,D,go] using roundSum (fun t => f (put x i t))
theorem KDoff {i j : Axis} (h : i ≠ j) (f : Field n) (x : X n) :
    D i (K j f) x = K j (D i f) x := by
  simp [K,D,slide h,distribution,show go i x j = x j by simp [go,Ne.symm h]]
theorem SDoff {i j : Axis} (h : i ≠ j) (f : Field n) (x : X n) :
    S j (D i f) x = D i (S j f) x := by simp [S,D,slide h,total,distribution]

theorem Dcomm (i j : Axis) (f : Field n) (x : X n) :
    D i (D j f) x = D j (D i f) x := by
  simp only [D,commute j i]
  simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

def grad (f : Field n) : Edge n := fun i => D i f
def curl (a : Edge n) : Face n := fun i j x => D i (a j) x ^^ D j (a i) x
def shift (B : Face n) (a : Edge n) : Face n := fun i j x => B i j x ^^ curl a i j x
def loops (a : Edge n) (i : Axis) (x : X n) := S i (a i) x
def flux (B : Face n) (i j : Axis) (x : X n) := S i (S j (B i j)) x
structure Closed (B : Face n) : Prop where
  diag : ∀ i x, B i i x = false
  symm : ∀ i j, B i j = B j i
  cube : ∀ i j k x, D i (B j k) x = (D j (B i k) x ^^ D k (B i j) x)

theorem shuffle (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
theorem cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  simp [← Bool.xor_assoc]
theorem prodCancel (a b c : Bool) : ((a ^^ b) ^^ (a ^^ c)) = (b ^^ c) := by
  rw [shuffle]; simp

theorem curlGrad (f : Field n) (i j : Axis) (x : X n) : curl (grad f) i j x = false := by
  simp only [curl,grad,Dcomm i j,Bool.xor_self]
theorem DD (i : Axis) (a b : Field n) (x : X n) :
    D i (fun y => a y ^^ b y) x = (D i a x ^^ D i b x) := by
  simp only [D]; apply shuffle
theorem SS (i : Axis) (a b : Field n) (x : X n) :
    S i (fun y => a y ^^ b y) x = (S i a x ^^ S i b x) := by
  simp only [S,total,distribution]
theorem closedCurl (a : Edge n) : Closed (curl a) where
  diag i x := Bool.xor_self _
  symm i j := by funext; apply Bool.xor_comm
  cube i j k x := by
    unfold curl; simp only [DD,Dcomm j i,Dcomm k i,Dcomm k j]
    rw [shuffle _ (D j (D k (a i)) x)]
    simp
theorem changeClosed {B : Face n} (h : Closed B) (a : Edge n) : Closed (shift B a) where
  diag i x := by simp [shift,h.diag,(closedCurl a).diag]
  symm i j := by unfold shift; simp only [h.symm i j,(closedCurl a).symm i j]
  cube i j k x := by
    unfold shift; simp only [DD,h.cube i j k,(closedCurl a).cube i j k]
    apply shuffle
theorem shiftTwice (B : Face n) (a b : Edge n) :
    shift (shift B a) b = shift B (fun i x => a i x ^^ b i x) := by
  funext i j x
  simp only [shift,curl,DD]; simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem loopGrad (f : Field n) (i : Axis) (x : X n) : loops (grad f) i x = false :=
  SD _ _ _
theorem fluxCurl (a : Edge n) (i j : Axis) (x : X n) : flux (curl a) i j x = false := by
  by_cases h : i = j
  · subst j; simp [flux,(closedCurl a).diag,S,total,zeros]
  · unfold flux curl
    rw [show S j _ = D i (S j (a j)) from
          funext fun y => by rw [SS,SD,SDoff h,Bool.xor_false]]
    exact SD _ _ _
theorem changeFlux (B : Face n) (a : Edge n) (i j : Axis) (x : X n) :
    flux (shift B a) i j x = flux B i j x := by
  unfold flux shift
  rw [show S j (fun x => B i j x ^^ curl a i j x) =
      (fun x => S j (B i j) x ^^ S j (curl a i j) x) from funext (SS _ _ _)]
  rw [SS,show S i (S j (curl a i j)) x = false from fluxCurl _ _ _ _,Bool.xor_false]

/-- Homotopy in one direction. q says whether the cell contains the axis. -/
def gate (q : Bool) (t : Tick n) := if q then last t else true
def P (i : Axis) (q : Bool) (f : Field n) : Field n :=
  fun x => gate q (x i) && (if q then S i f x else f (put x i 0))
def Normal (i : Axis) (q : Bool) (f : Field n) :=
  ∀ (x : X n) (t : Tick n), f (put x i t) = (gate q t && f (put x i (Fin.last n)))
theorem pNormal (i : Axis) (q : Bool) (f : Field n) : Normal i q (P i q f) := by
  intro x t
  cases q <;> simp [P,S,gate,last]
theorem pPreserve {i j : Axis} (h : i ≠ j) {q r : Bool} {f : Field n}
    (hf : Normal i q f) : Normal i q (P j r f) := by
  intro x t
  cases r
  · simp only [P,gate,Bool.false_eq_true,if_false,Bool.true_and]
    rw [swap x h t,swap x h (Fin.last n),hf]
    rfl
  · simp only [P,offPut x (Ne.symm h),ite_true,S,total]
    have e : (fun s => f (put (put x i t) j s)) =
        (fun s => gate q t && f (put (put x i (Fin.last n)) j s)) := by
      funext s; rw [swap x h t,swap x h (Fin.last n),hf]
    rw [e,factor]
    ac_rfl

def inside (i j k : Axis) := decide (i = j ∨ i = k)
def project (i : Axis) (B : Face n) : Face n :=
  fun j k => P i (inside i j k) (B j k)
def homotopy (i : Axis) (B : Face n) : Edge n := fun j => K i (B i j)
theorem Kzero (i : Axis) : K (n:=n) i (fun _ => false) = (fun _ => false) := by
  funext x; apply zeros
theorem projectShift (i : Axis) {B : Face n} (h : Closed B) :
    project i B = shift B (homotopy i B) := by
  funext j k x
  have dz : D j (K i (B i i)) x = false := by simp [D,K,h.diag,zeros]
  have ez : D k (K i (B i i)) x = false := by simp [D,K,h.diag,zeros]
  by_cases a : i = j
  · subst j
    simp only [project,inside,eq_self, true_or,decide_true,P,gate,ite_true,shift,
      curl,homotopy,ez,Bool.xor_false,DK,cancel]
  by_cases b : i = k
  · subst k
    simp only [project,inside,eq_self, or_true,decide_true,P,gate,ite_true,shift,
      curl,homotopy,dz,Bool.false_xor,DK,h.symm j i,cancel]
  have e : (K i (D j (B i k)) x ^^ K i (D k (B i j)) x) = K i (D i (B j k)) x := by
    simp only [K,h.cube i j k,distribution]
  simp only [project,inside,a,b,or_self,decide_false,P,gate,Bool.false_eq_true,if_false,
    Bool.true_and,shift,curl,homotopy,KDoff (Ne.symm a),KDoff (Ne.symm b),e,KD,cancel]

/-- Executable primitive in reverse list order. -/
def build (B : Face n) : List Axis → Edge n
  | [] => fun _ _ => false
  | i::l =>
    let a := build B l
    fun j x => a j x ^^ homotopy i (shift B a) j x

theorem moveList {B : Face n} (h : Closed B) (l : List Axis) :
    ∀ i ∈ l, ∀ j k, Normal i (inside i j k) (shift B (build B l) j k) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [build,← shiftTwice,← projectShift i (changeClosed h (build B l))]
    intro r hr j k
    by_cases e : r = i
    · subst r; exact pNormal _ _ _
    · exact pPreserve e (ih r ((List.mem_cons.mp hr).resolve_left e) j k)

def corner (n : Nat) : X n := fun _ => Fin.last n
theorem allAxes : ∀ i : Axis, i ∈ [0,1,2,3] := by decide
theorem finalSite (x : X n) :
    put (put (put (put x 0 (Fin.last n)) 1 (Fin.last n)) 2 (Fin.last n)) 3 (Fin.last n)
    = corner n := by
  funext j
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
    (by decide : ∀ j : Axis, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j
  rcases h with rfl|rfl|rfl|rfl <;> rfl

def panel (j k : Axis) (b : Bool) : Field n :=
  fun x => last (x j) && last (x k) && b
theorem normalized {f : Field n} (j k : Axis)
    (hf : ∀ i, Normal i (inside i j k) f) :
    f = panel j k (f (corner n)) := by
  funext x
  have val (i : Axis) (y : X n) :
      f y = (gate (inside i j k) (y i) && f (put y i (Fin.last n))) := by
    simpa only [samePut] using hf i y (y i)
  by_cases a : last (x j) = true
  · by_cases b : last (x k) = true
    · have move (y : X n) (i : Axis) (e : y i = x i) :
          f y = f (put y i (Fin.last n)) := by
        rw [val i y,e]
        by_cases u : i = j
        · subst i; simp [gate,a]
        by_cases v : i = k
        · subst i; simp [gate,b]
        simp [gate,inside,u,v]
      unfold panel
      rw [a,b,Bool.true_and,Bool.true_and,move x 0 rfl,move (put x 0 _) 1 rfl,
          move (put (put x 0 _) 1 _) 2 rfl,
          move (put (put (put x 0 _) 1 _) 2 _) 3 rfl,finalSite]
    · rw [val k x]; simp [gate,inside,panel,b]
  · rw [val j x]; simp [gate,inside,panel,a]

theorem panelFlux (i j : Axis) (h : i ≠ j) (b : Bool) (x : X n) :
    S i (S j (panel i j b)) x = b := by
  have e : S j (panel i j b) = (fun y : X n => last (y i) && b) := by
    funext y
    unfold S panel
    have e' : (fun t => last (put y j t i) && last (put y j t j) && b) =
        (fun t => last t && (last (y i) && b)) := by
      funext t
      rw [atPut,offPut _ h]; ac_rfl
    rw [e',wrapSum]
  rw [e]; simp only [S,atPut,wrapSum]

def sheets (b : Axis → Axis → Bool) : Face n := fun i j => panel i j (b i j)
def periods (B : Face n) : Axis → Axis → Bool := fun i j => flux B i j (corner n)
def fixSheets (B : Face n) := build B [0,1,2,3]
theorem explicitPrimitive {B : Face n} (h : Closed B) :
    shift B (fixSheets B) = sheets (periods B) := by
  let a := fixSheets B
  have ha := moveList h [0,1,2,3]
  change shift B a = _
  funext i j
  have p := normalized i j (fun d => ha d (allAxes d) i j)
  by_cases e : i = j
  · subst j; funext x
    simp [sheets,panel,periods,flux,(changeClosed h a).diag,h.diag,S,total,zeros]
  have q : periods B i j = shift B a i j (corner n) := by
    unfold periods
    rw [← changeFlux B a]
    unfold flux; exact (congrArg (fun f => S i (S j f) (corner n)) p).trans (panelFlux i j e _ _)
  unfold sheets
  rw [q]; exact p

theorem reduceClosed {B : Face n} (h : Closed B) : ∃ a, shift B a = sheets (periods B) :=
  ⟨fixSheets B,explicitPrimitive h⟩

theorem classify {B C : Face n} (hB : Closed B) (hC : Closed C) :
    (∃ a, shift B a = C) ↔ periods B = periods C := by
  constructor
  · rintro ⟨a,rfl⟩
    funext i j; exact (changeFlux _ _ _ _ _).symm
  · intro e
    obtain ⟨a,ha⟩ := reduceClosed hB
    obtain ⟨b,hb⟩ := reduceClosed hC
    refine ⟨fun i x => a i x ^^ b i x,?_⟩
    rw [← shiftTwice,ha,e,← hb]
    funext i j x
    simp [shift,Bool.xor_assoc]

theorem transversal {B : Face n} (h : Closed B) (i j : Axis) (x : X n) :
    flux B i j x = periods B i j := by
  by_cases e : i = j
  · subst j; simp [periods,flux,h.diag,S,total,zeros]
  obtain ⟨a,ha⟩ := reduceClosed h
  rw [← changeFlux B a,ha]
  exact panelFlux i j e _ x

/-- Flat signs modulo site changes have only four periods. -/
def Flat (a : Edge n) := ∀ i j x, D i (a j) x = D j (a i) x
def modify (a : Edge n) (f : Field n) : Edge n := fun i x => a i x ^^ D i f x
theorem modifyFlat {a : Edge n} (h : Flat a) (f : Field n) : Flat (modify a f) := by
  intro i j x
  unfold modify
  rw [DD, DD, Dcomm i j, h i j]
theorem modifyLoops (a : Edge n) (f : Field n) (i : Axis) (x : X n) :
    loops (modify a f) i x = loops a i x := by
  unfold loops modify; rw [SS,SD,Bool.xor_false]
theorem moveEdge (i : Axis) {a : Edge n} (h : Flat a) :
    (fun j => P i (inside i j j) (a j)) = modify a (K i (a i)) := by
  funext j x
  by_cases e : i = j
  · subst j; simp [modify,inside,P,gate,DK,cancel]
  · have q : D j (a i) = D i (a j) := funext (h j i)
    simp [modify,inside,P,gate,e,KDoff (Ne.symm e),q,KD,cancel]
theorem moveFlat {a : Edge n} (h : Flat a) (l : List Axis) :
    ∃ f : Field n, ∀ i ∈ l, ∀ j, Normal i (inside i j j) (modify a f j) := by
  induction l with
  | nil => exact ⟨fun _ => false, by simp⟩
  | cons i l ih =>
    obtain ⟨f,hf⟩ := ih
    let g := K i (modify a f i)
    have e : modify a (fun x => f x ^^ g x) = modify (modify a f) g := by
      funext j x; simp only [modify,DD,Bool.xor_assoc]
    refine ⟨fun x => f x ^^ g x,?_⟩
    rw [e,← moveEdge i (modifyFlat h f)]
    intro r hr j
    by_cases t : r = i
    · subst r; exact pNormal _ _ _
    · exact pPreserve t (hf r ((List.mem_cons.mp hr).resolve_left t) j)
def seams (s : Axis → Bool) : Edge n := fun i x => last (x i) && s i
def hol (a : Edge n) : Axis → Bool := fun i => loops a i (corner n)
theorem seamLoops (s : Axis → Bool) (i : Axis) (x : X n) : loops (seams s) i x = s i := by
  simp only [loops,S,seams,atPut,wrapSum]
theorem seamFlat (s : Axis → Bool) : Flat (seams (n:=n) s) := by
  intro i j x
  by_cases e : i = j
  · rw [e]
  simp [D,seams,go,e,Ne.symm e]
theorem reduceFlat {a : Edge n} (h : Flat a) : ∃ f, modify a f = seams (hol a) := by
  obtain ⟨f,hf⟩ := moveFlat h [0,1,2,3]
  refine ⟨f,?_⟩
  funext i
  have p := normalized i i (fun d => hf d (allAxes d) i)
  have e : modify a f i = seams (fun j => modify a f j (corner n)) i := by
    funext x; simpa [panel,seams] using congrFun p x
  have q : hol a i = modify a f i (corner n) := by
    unfold hol; rw [← modifyLoops a f]
    exact (congrArg (fun g => S i g (corner n)) e).trans (seamLoops _ _ _)
  exact e.trans (by unfold seams; rw [q])
theorem classifyFlat {a b : Edge n} (ha : Flat a) (hb : Flat b) :
    (∃ f, modify a f = b) ↔ hol a = hol b := by
  constructor
  · rintro ⟨f,rfl⟩
    funext i; exact (modifyLoops _ _ _ _).symm
  · intro e
    obtain ⟨f,hf⟩ := reduceFlat ha
    obtain ⟨g,hg⟩ := reduceFlat hb
    refine ⟨fun x => f x ^^ g x,?_⟩
    have q : modify a f = modify b g := by rw [hf,hg,e]
    funext i x
    change (_ ^^ D _ _ _) = _
    rw [DD, ← Bool.xor_assoc,show (a i x ^^ D i f x) = (b i x ^^ D i g x) from
      congrFun (congrFun q i) x]
    simp [Bool.xor_assoc]
theorem constantFlat (s : Axis → Bool) : Flat (n:=n) (fun i _ => s i) := by
  intro i j x; simp [D]
theorem evenUniform (s : Axis → Bool) (k : Nat) :
    ∃ f, modify (n:=k+k+1) (fun _ _ => false) f = (fun i _ => s i) := by
  have e (m : Nat) (b : Bool) (h : 2*m ≤ k+k+2) :
      partialSum (fun _ : Tick (k+k+1) => b) (2*m) = false := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ,partialSum,partialSum,ih (by omega)]
      simp [show 2*m ≤ k+k+1 by omega,show 2*m+1 ≤ k+k+1 by omega]
  apply (classifyFlat (constantFlat _) (constantFlat _)).mpr
  funext i
  unfold hol loops S total
  rw [show k+k+1+1 = 2*(k+1) by omega, e (k+1) false (by omega),e (k+1) (s i) (by omega)]

theorem seamClasses (s t : Axis → Bool) :
    (∃ f, modify (n:=n) (seams s) f = seams t) ↔ s = t := by
  rw [classifyFlat (seamFlat s) (seamFlat t)]
  have H (u : Axis → Bool) : hol (n:=n) (seams u) = u := funext fun i => seamLoops _ i _
  rw [H,H]
end Torus
#print axioms Torus.explicitPrimitive
#print axioms Torus.evenUniform
#print axioms Torus.seamClasses
#print axioms Torus.closedCurl
#print axioms Torus.changeClosed
#print axioms Torus.changeFlux
#print axioms Torus.reduceClosed
#print axioms Torus.transversal
#print axioms Torus.classify
#print axioms Torus.reduceFlat
#print axioms Torus.classifyFlat
