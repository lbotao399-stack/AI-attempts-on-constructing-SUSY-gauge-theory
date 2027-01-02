import ActualNativeWilsonRouterJan02

/-! Actual native numbered raw quadratic and reference contraction
labels. All path addresses retain their original factor order and
physical structural keep. Uncompiled source candidate. -/
noncomputable section
namespace YM.CF.Py.Rate
open YM YM.Lattice YM.CF YM.CF.Tulip YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree
open YM.CF.SU YM.CF.Fock Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator Classical
attribute [local instance] YM.CF.opCStarAlgebra
variable {n : Side}

/-- The Boolean endpoint selects U (true) or V (false). -/
inductive SmoothNativeFactorJan02 (n : Side)
  | pair
  | wilson (endpoint : Bool)
  | defect (edge : reach n)
  | group (endpoint : Bool)
  | short (endpoint : Bool) (power : ℕ)

def smoothNativeFactorMatrixJan02 (q : ℕ) (a : ℝ) (U V : Pane n) :
    SmoothNativeFactorJan02 n → Op (Single n)
  | .pair => smoothNativePairingJan02 n
  | .wilson b => dome n (profile (if b then U else V))
  | .defect e => smoothWilsonDefectJan02 U V e
  | .group b => smoothGroupedSlackJan02 q a (dome n (profile (if b then U else V)))
  | .short b k => (slack (dome n (profile (if b then U else V))))^k

/-- Complete structural per-factor nonzero *possibility*, independent of
its actual value. Include periodic coincidences and every legal child. -/
def smoothNativeFactorKeepJan02 (q : ℕ) (f : SmoothNativeFactorJan02 n)
    (u v : Single n) : Prop :=
  let x := u.1.1; let y := v.1.1
  match f with
  | .pair => x=y
  | .wilson _ => separation x y ≤ 1
  | .defect e => ∃ z : Site n, ∃ i : Axis, ∃ b : Bool,
      smoothChildEdgeJan02 z i b=e ∧
        ((x=z ∧ y=z+step i) ∨ (y=z ∧ x=z+step i))
  | .group _ => separation x y ≤ 2*q
  | .short _ k => separation x y ≤ 2*k

/-- Exactly the original q full blocks, followed by one short block even
where it is a unit. No disappearance of a structural zero-length factor. -/
def smoothPowerFactorsJan02 (q k : ℕ) (b : Bool) : List (SmoothNativeFactorJan02 n) :=
  List.replicate (k/q) (.group b) ++ [.short b (k%q)]

/-- Three original bilateral projector difference terms. The latter two
are separately numbered H*D and D*Hstar, with original j<k. -/
inductive SmoothNativeLeafJan02
  | direct (k : ℕ)
  | insertLeft (k j : ℕ) (lt : j<k)
  | insertRight (k j : ℕ) (lt : j<k)

def smoothLeafFactorsJan02 (q : ℕ) (e : reach n) :
    SmoothNativeLeafJan02 → List (SmoothNativeFactorJan02 n)
  | .direct k => [.pair,.defect e] ++ smoothPowerFactorsJan02 q k false
  | .insertLeft k j _ =>
      [.pair,.wilson true] ++ smoothPowerFactorsJan02 q j true ++
      [.wilson true,.defect e] ++ smoothPowerFactorsJan02 q (k-1-j) false
  | .insertRight k j _ =>
      [.pair,.wilson true] ++ smoothPowerFactorsJan02 q j true ++
      [.defect e,.wilson false] ++ smoothPowerFactorsJan02 q (k-1-j) false

def smoothLeafWeightJan02 : SmoothNativeLeafJan02 → ℝ
  | .direct k => SignScalar.c k/32
  | .insertLeft k _ _ => -SignScalar.c k/(32*256)
  | .insertRight k _ _ => -SignScalar.c k/(32*256)

/-- Actual finite ordered path through arbitrary listed native factors.
If a factor is its zero-length short identity, its structural address is
retained; its matrix coefficient enforces equality in full Single mode. -/
abbrev SmoothNativeMatrixPathJan02 (f : List (SmoothNativeFactorJan02 n)) :=
  Fin (f.length+1) → Single n

def smoothNativePathKeepJan02 (q : ℕ) (f : List (SmoothNativeFactorJan02 n))
    (p : SmoothNativeMatrixPathJan02 f) : Prop :=
  ∀ i : Fin f.length, smoothNativeFactorKeepJan02 q (f.get i) (p i.castSucc) (p i.succ)

def smoothNativePathValueJan02 (q : ℕ) (a : ℝ) (U V : Pane n)
    (f : List (SmoothNativeFactorJan02 n)) (p : SmoothNativeMatrixPathJan02 f) : ℂ :=
  ∏ i : Fin f.length, smoothNativeFactorMatrixJan02 q a U V (f.get i) (p i.castSucc) (p i.succ)

def smoothNativePathPivotsJan02 (f : List (SmoothNativeFactorJan02 n))
    (p : SmoothNativeMatrixPathJan02 f) : List (Seat n) :=
  List.ofFn fun i => node (p i).1.1

/-- Reference contraction expansion of Pstar or 1-Pstar. This is the
actual constant half-identity plus signed native positive projector
series. The Boolean selects Pstar=true or complement=false. -/
inductive SmoothNativeContractJan02
  | identity (occupied : Bool)
  | spectral (occupied : Bool) (k : ℕ)

def smoothContractFactorsJan02 (q : ℕ) :
    SmoothNativeContractJan02 → List (SmoothNativeFactorJan02 n)
  | .identity _ => []
  | .spectral _ k => [.wilson false] ++ smoothPowerFactorsJan02 q k false

def smoothContractWeightJan02 : SmoothNativeContractJan02 → ℝ
  | .identity _ => 1/2
  | .spectral b k => if b then SignScalar.c k/32 else -SignScalar.c k/32

/-- Canonical exterior monomial and original native left derivative sign;
each contraction carries the removed label until the support graph joins. -/
structure SmoothNativeMonoJan02 (n : Side) where
  mode : Finset (Dwell n)
  coefficient : ℂ

def smoothWedgeJan02 (i : Dwell n) (m : SmoothNativeMonoJan02 n) :
    SmoothNativeMonoJan02 n :=
  ⟨insert i m.mode, if i∈m.mode then 0 else parity i m.mode*m.coefficient⟩

def smoothDeleteJan02 (i : Dwell n) (m : SmoothNativeMonoJan02 n) :
    SmoothNativeMonoJan02 n :=
  ⟨m.mode.erase i, if i∈m.mode then parity i m.mode*m.coefficient else 0⟩

/-- Actual raw ordered X_i has annihilation generator plus fixed local
J-weighted creation generator, not an independently centered field. -/
def smoothRawSlotOptionsJan02 (i : Single n) :
    List (Dwell n × ℂ) :=
  ((false,i),1) :: ((Finset.univ.filter fun j : Single n => j.1.1=i.1.1).toList.map fun j =>
    ((true,j),smoothNativePairingJan02 n i j))

/-- Creation raw option true carries P_{j,i} contraction with a
negative excitation slot. Annihilation false carries (1-P)_{i,j}
contraction with a positive excitation slot. This exact orientation
orders the reference path endpoints. -/
def smoothContractEndpointsJan02 (i : Dwell n) (j : Dwell n) :
    Single n × Single n :=
  if i.1 then (j.2,i.2) else (i.2,j.2)

def smoothContractEligibleJan02 (i : Dwell n) (j : Dwell n)
    (m : SmoothNativeMonoJan02 n) : Prop := j∈m.mode ∧ j.1≠i.1

/-- One actual numbered raw quadratic term. No independent source bank:
all factors are generated by the native bilateral D_e address above. -/
structure SmoothNativeRawAtomJan02 (n : Side) (q : ℕ) where
  edge : reach n
  leaf : SmoothNativeLeafJan02
  path : SmoothNativeMatrixPathJan02 (smoothLeafFactorsJan02 q edge leaf)

def smoothRawAtomValueJan02 (q : ℕ) (a : ℝ) (U V : Pane n)
    (A : SmoothNativeRawAtomJan02 n q) : ℂ :=
  let f := smoothLeafFactorsJan02 q A.edge A.leaf
  if smoothNativePathKeepJan02 q f A.path then
    (smoothLeafWeightJan02 A.leaf / 2 : ℝ) • smoothNativePathValueJan02 q a U V f A.path
  else 0

def smoothRawAtomSlotsJan02 (q : ℕ) (A : SmoothNativeRawAtomJan02 n q) :
    Single n × Single n :=
  (A.path ⟨0,Nat.zero_lt_succ _⟩,
   A.path ⟨(smoothLeafFactorsJan02 q A.edge A.leaf).length,Nat.lt_succ_self _⟩)

def smoothRawAtomPivotsJan02 (q : ℕ) (A : SmoothNativeRawAtomJan02 n q) :
    List (Seat n) := smoothNativePathPivotsJan02 (smoothLeafFactorsJan02 q A.edge A.leaf) A.path

/-- Reference path address and exact raw ordered contraction choice. All
eligible tests refer to complete mode labels, not coefficient values. -/
structure SmoothNativeContractPathJan02 (n : Side) (q : ℕ) where
  kind : SmoothNativeContractJan02
  path : SmoothNativeMatrixPathJan02 (smoothContractFactorsJan02 (n:=n) q kind)

def smoothContractOccupiedJan02 : SmoothNativeContractJan02 → Bool
  | .identity b => b
  | .spectral b _ => b

def smoothContractPathValueJan02 (q : ℕ) (a : ℝ) (V : Pane n)
    (i j : Dwell n) (P : SmoothNativeContractPathJan02 n q) : ℂ :=
  let f := smoothContractFactorsJan02 (n:=n) q P.kind
  let uv := smoothContractEndpointsJan02 i j
  if smoothContractOccupiedJan02 P.kind=i.1 ∧
      P.path ⟨0,Nat.zero_lt_succ _⟩=uv.1 ∧
      P.path ⟨f.length,Nat.lt_succ_self _⟩=uv.2 ∧
      smoothNativePathKeepJan02 q f P.path then
    (smoothContractWeightJan02 P.kind : ℂ) • smoothNativePathValueJan02 q a V V f P.path
  else 0

def smoothContractPathPivotsJan02 (q : ℕ) (P : SmoothNativeContractPathJan02 n q) :
    List (Seat n) := smoothNativePathPivotsJan02 (smoothContractFactorsJan02 (n:=n) q P.kind) P.path

/-- Keep true chronological raw occurrence provenance even after a
contraction removes the current exterior mode. Owner identity is the
actual physical seed set, not a global enumeration index. -/
structure SmoothRibbonBranchJan02 (n : Side) where
  mono : SmoothNativeMonoJan02 n
  origin : Dwell n → Option (Support (More n))
  readPaths : List (Support (More n) × List (Seat n))
  joins : List (Support (More n) × Support (More n))

def smoothRibbonUnitJan02 : SmoothRibbonBranchJan02 n :=
  ⟨⟨∅,1⟩,fun _=>none,[],[]⟩

def smoothRibbonScaleJan02 (z : ℂ) (S : SmoothRibbonBranchJan02 n) :
    SmoothRibbonBranchJan02 n :=
  { S with mono := { S.mono with coefficient := z*S.mono.coefficient } }

/-- Raw creation/removal option already selected from the actual local
X_i expansion. Wedge duplicate remains an exact zero branch. -/
def smoothRibbonWedgeJan02 (D : Support (More n)) (i : Dwell n)
    (S : SmoothRibbonBranchJan02 n) : SmoothRibbonBranchJan02 n :=
  { S with mono := smoothWedgeJan02 i S.mono
           origin := if i∈S.mono.mode then S.origin else Function.update S.origin i (some D) }

/-- Exact left contraction: raw slot i contracts the original surviving
opposite excitation j. The actual path and source-owner link are retained
before deleting j. No numerical zero geometry pruning. -/
def smoothRibbonContractJan02 (q : ℕ) (a : ℝ) (V : Pane n)
    (D : Support (More n)) (i j : Dwell n) (P : SmoothNativeContractPathJan02 n q)
    (S : SmoothRibbonBranchJan02 n) : SmoothRibbonBranchJan02 n :=
  let z := if smoothContractEligibleJan02 i j S.mono then smoothContractPathValueJan02 q a V i j P else 0
  let W := smoothRibbonScaleJan02 z { S with mono := smoothDeleteJan02 j S.mono }
  { W with origin := Function.update S.origin j none
           readPaths := (D,smoothContractPathPivotsJan02 q P)::S.readPaths
           joins := match S.origin j with
             | none => S.joins
             | some D' => (D,D')::S.joins }

/-- Original fourth-root charge action on an already selected raw
creation/removal term. Whole exponent is averaged over r:Fin4, not each
quadratic or letter separately. -/
def smoothRawPhaseJan02 (r : Fin 4) (i : Dwell n) : ℂ :=
  if i.1 then Complex.I^r.val else (-Complex.I)^r.val

/-- Literal local raw-slot coefficient, including the unit annihilation
letter and J-weighted creation letters at the same physical site. -/
def smoothRawOptionWeightJan02 (i : Single n) (d : Dwell n) : ℂ :=
  if d.1 then
    if d.2.1.1=i.1.1 then smoothNativePairingJan02 n i d.2 else 0
  else if d.2=i then 1 else 0

inductive SmoothRawActionChoiceJan02 (n : Side) (q : ℕ)
  | wedge
  | contract (j : Dwell n) (path : SmoothNativeContractPathJan02 n q)

structure SmoothRawLetterChoiceJan02 (n : Side) (q : ℕ) where
  option : Dwell n
  action : SmoothRawActionChoiceJan02 n q

def smoothApplyRawLetterJan02 (q : ℕ) (a : ℝ) (V : Pane n)
    (D : Support (More n)) (phase : Fin 4) (i : Single n)
    (C : SmoothRawLetterChoiceJan02 n q) (S : SmoothRibbonBranchJan02 n) :
    SmoothRibbonBranchJan02 n :=
  let z := smoothRawOptionWeightJan02 i C.option * smoothRawPhaseJan02 phase C.option
  smoothRibbonScaleJan02 z (match C.action with
  | .wedge => smoothRibbonWedgeJan02 D C.option S
  | .contract j P => smoothRibbonContractJan02 q a V D C.option j P S)

/-- Both actual raw letters of one quadratic occurrence, in original
operator order; action on the state is right letter before left. -/
structure SmoothRawAtomChoiceJan02 (n : Side) (q : ℕ) where
  atom : SmoothNativeRawAtomJan02 n q
  left : SmoothRawLetterChoiceJan02 n q
  right : SmoothRawLetterChoiceJan02 n q

def smoothApplyRawAtomJan02 (q : ℕ) (a : ℝ) (U V reference : Pane n)
    (D : Support (More n)) (phase : Fin 4)
    (C : SmoothRawAtomChoiceJan02 n q) (S : SmoothRibbonBranchJan02 n) :
    SmoothRibbonBranchJan02 n :=
  let ij := smoothRawAtomSlotsJan02 q C.atom
  let W := { S with readPaths := (D,smoothRawAtomPivotsJan02 q C.atom)::S.readPaths }
  smoothRibbonScaleJan02 (smoothRawAtomValueJan02 q a U V C.atom)
    (smoothApplyRawLetterJan02 q a reference D phase ij.1 C.left
       (smoothApplyRawLetterJan02 q a reference D phase ij.2 C.right W))

/-- Whole original owner exponential term: one list of numbered raw
quadratic atoms and one fourth-root phase choice for their entire
operator product. The physical changed-edge roster is structural. -/
structure SmoothRawOwnerChoiceJan02 (n : Side) (q : ℕ) where
  phase : Fin 4
  atoms : List (SmoothRawAtomChoiceJan02 n q)

def smoothApplyRawOwnerJan02 (q : ℕ) (a : ℝ) (U V reference : Pane n)
    (D : Support (More n)) (edges : Finset (reach n)) (scalar : ℂ)
    (C : SmoothRawOwnerChoiceJan02 n q) (S : SmoothRibbonBranchJan02 n) :
    SmoothRibbonBranchJan02 n :=
  let W := C.atoms.foldr (smoothApplyRawAtomJan02 q a U V reference D C.phase) S
  let v := if ∀ i∈C.atoms,i.atom.edge ∈ edges then scalar else 0
  -- one true original factorial; the whole phase average has divisor4.
  smoothRibbonScaleJan02 (v/(4*(C.atoms.length.factorial:ℂ))) W

end YM.CF.Py.Rate
end
