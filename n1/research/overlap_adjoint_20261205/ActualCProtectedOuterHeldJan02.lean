import ActualFreshCShortPhysicalSelectorJan02
import B7ActualOldOccupiedPostOuterArgumentAndGrade432
import ActualProtectedHeldRelativeLog432
import OriginalActualReplicaPlaquette851
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Source-only direct actual protected C outer profile at the original
fresh representation choice. Original held a is the same actual Aσ
coordinate, V the same actual coarse field, and each coarse b is the
physical axial positive-chart logarithm. Keep the original complete
numerical argument list; actual frame paths are read dependencies, not
extra arbitrary profile arguments. Legacy original outer-argument
alias equality and exact selected profile list are retained as receipts.
Do not infer a chart from the numerical value of a totalized log.
-/
noncomputable section
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851
open scoped BigOperators Matrix

variable {N M : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable {I RR : Type} [Fintype I] [DecidableEq I] [Fintype RR]
variable (A : ActualOrdinaryHeldPhysicalCoordinates N I RR)

/-- Literal same actual physical held vector, including zero missing
coordinates and the original fixed unused completion. -/
def actualCOuterHeldA (z : A.used→ℝ) (e : Link N.val × Fin 3) : ℝ :=
  actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
    (actualHeldCompletion A.used z A.unused) e

theorem actualCOuterRaw_link (L : ℕ) (V : Config M.val) (z : A.used→ℝ)
    (e : Link N.val) (hf : A.frozen e=false)
    (hcopy : A.Ubar e=centeredReplica L V e) :
    A.rawNative z e=actualFrameExpGroup (fun c=>actualCOuterHeldA A z (e,c))*centeredReplica L V e := by
  simp [ActualOrdinaryHeldPhysicalCoordinates.rawNative,actualHeldNativeField,
    actualCOuterHeldA,hf,hcopy]

/-- Coarse copied link reads of actual stored fine links: precisely
physical parent crossings, with original centered convention. -/
def actualCOuterCoarseFromFine (L : ℕ) (fine : Finset (Link N.val)) : Finset (Link M.val) := by
  classical
  exact (fine.filter (fun e=>crosses L e.1 e.2)).image
    (fun e=>(physicalParent (m:=M.val) L e.1,e.2))

theorem actualCOuterCoarseFromFine_mem (L : ℕ) (fine : Finset (Link N.val))
    (e : Link N.val) (he : e∈fine) (hc : crosses L e.1 e.2) :
    (physicalParent (m:=M.val) L e.1,e.2)∈actualCOuterCoarseFromFine (M:=M) L fine := by
  exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hc⟩,rfl⟩

/-- Fresh PURE C choice, before fit. The route is the actual selected
original axial coordinate path convention for the tagged root and
admitted rectangle, including its H channel. Legacy larger numerical
hulls and argument lists must be retained, not shrunk by this builder. -/
def actualCFreshOuterHull (L : ℕ) (cut : Paper.Lattice N)
    (R : ActualCScalarRecord N) (route : Site M.val→List Step) :
    ActualOldOccupiedShortAxialHull432 N M where
  anchor := physicalParent (m:=M.val) L (actualCScalarRoot cut R)
  route := route
  fine := actualFreshCNumerical cut (actualCScalarFreshGeometry R)
  coarse := actualCOuterCoarseFromFine (M:=M) L
    (actualFreshCNumerical cut (actualCScalarFreshGeometry R))

variable (h : ActualOldOccupiedShortAxialHull432 N M)
variable (L : ℕ) (V : Config M.val)

/-- One profile per distinct physical b or a vector of the fresh
complete numerical link set. Tree a=0 is harmless (χout(0)=1).
An existing numbered argument list from an already selected source
must be kept as that list; no equality from set membership alone. -/
def actualCFreshOuterArguments : List (ActualOldOccupiedOuterArgument432 N M) :=
  h.coarse.toList.map ActualOldOccupiedOuterArgument432.coarse ++
    h.fine.toList.map ActualOldOccupiedOuterArgument432.fine

/-- Exact complete protected numerical argument registry: every
coarse logarithm is profiled, every fine active physical vector is
profiled, and no argument outside the original numerical hull is
silently evaluated. Tree/absent active vectors are exactly zero. A
legacy original list retains its original occurrences, even if it
contains repeated arguments. -/
structure ActualCProtectedProfileArgs where
  args : List (ActualOldOccupiedOuterArgument432 N M)
  coarseExact : ∀ e : Link M.val,
    ActualOldOccupiedOuterArgument432.coarse e∈args ↔ e∈h.coarse
  fineIn : ∀ e : Link N.val,
    ActualOldOccupiedOuterArgument432.fine e∈args → e∈h.fine
  activeFineAll : ∀ e∈h.fine, (∃i:I,(A.w.loc i).1=e) →
    ActualOldOccupiedOuterArgument432.fine e∈args

def actualCFreshProtectedProfileArgs : ActualCProtectedProfileArgs A h where
  args := actualCFreshOuterArguments h
  coarseExact e := by
    simp [actualCFreshOuterArguments]
  fineIn e := by
    simp [actualCFreshOuterArguments]
  activeFineAll e he _ := by
    simp [actualCFreshOuterArguments,he]

theorem actualCOuterHeldAbsentZero (z : A.used→ℝ) (e : Link N.val)
    (he : ¬∃i:I,(A.w.loc i).1=e) (c : Fin 3) : actualCOuterHeldA A z (e,c)=0 := by
  unfold actualCOuterHeldA actualHeldCoordinate
  have hn : ¬∃i:I,A.w.loc i=(e,c) := by
    rintro ⟨i,hi⟩
    exact he ⟨i,congrArg Prod.fst hi⟩
  rw [dif_neg hn]

/-- Actual axial frame, true retained signed physical root path. -/
def actualCOuterFrame (x : Site M.val) : SU2 := signedTransport V h.anchor (h.route x)

def actualCOuterCoarseGroup (e : Link M.val) : SU2 :=
  actualCOuterFrame h V e.1 * V e * (actualCOuterFrame h V (advance e.1 e.2))⁻¹

def actualCOuterCoarseLog (e : Link M.val) : Fin 3→ℝ :=
  actualProtectedRelativeLog3 (actualCOuterCoarseGroup h V e)

def actualCOuterRotatedFineA (z : A.used→ℝ) (e : Link N.val) (c : Fin 3) : ℝ :=
  ∑d:Fin 3,adjColor (actualCOuterFrame h V (physicalParent (m:=M.val) L e.1)) c d *
    actualCOuterHeldA A z (e,d)

def actualCOuterArgumentValue (z : A.used→ℝ) :
    ActualOldOccupiedOuterArgument432 N M→Fin 3→ℝ
  | .coarse e => actualCOuterCoarseLog h V e
  | .fine e => actualCOuterRotatedFineA A h L V z e

def actualCOuterArgumentNorm (z : A.used→ℝ) (e : ActualOldOccupiedOuterArgument432 N M) : ℝ :=
  Real.sqrt (∑c:Fin 3,(actualCOuterArgumentValue A h L V z e c)^2)

/-- All actual queried physical axial frame endpoints and their complete
stored path read lists. They remain graph/raw V inputs, not independent
outer profile variables merely because they are path dependencies. -/
def actualCOuterFrameSites : Finset (Site M.val) :=
  (h.coarse.biUnion (fun e=>{e.1,advance e.1 e.2})) ∪
    h.fine.image (fun e=>physicalParent (m:=M.val) L e.1)

def actualCOuterCoarseReads : Finset (Link M.val) :=
  h.coarse ∪ (actualCOuterFrameSites h L).biUnion
    (fun x=>(actualRouteReads h.anchor (h.route x)).toFinset)

/-- The original actual output profile scale uses the input row t.
C_L,d are the fixed original protected-stencil/delay data, not a
per-label fit, and r is the same actual stage radius. -/
def actualCOuterRadius (C_L : ℝ) (d : ℕ) (r : ℝ) (v : ActualPhysicalRowScalars) : ℝ :=
  C_L*(1+r)^d*v.t

/-- Explicit allowed fresh original smooth radial shape. As a function
of the physical three-vector it depends polynomially on norm² before
smoothTransition, so is smooth at zero. Existing chosen χout is never
replaced by this new allowed fresh choice. -/
def actualCFreshChiOut (u : ℝ) : ℝ := Real.smoothTransition ((4-u^2)/3)

theorem actualCFreshChiOut_range (u : ℝ) : 0≤actualCFreshChiOut u ∧ actualCFreshChiOut u≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem actualCFreshChiOut_one (u : ℝ) (hu : 0≤u) (hu' : u≤1) : actualCFreshChiOut u=1 := by
  unfold actualCFreshChiOut
  apply Real.smoothTransition.one_of_one_le
  have h : u^2≤1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  linarith

theorem actualCFreshChiOut_zero (u : ℝ) (hu : 2≤u) : actualCFreshChiOut u=0 := by
  unfold actualCFreshChiOut
  apply Real.smoothTransition.zero_of_nonpos
  have h : 4≤u^2 := by nlinarith [sq_nonneg (u-2)]
  linarith

/-- Explicit true positive-chart gate PRECEDES log and analytic germ.
This is not the original short length/remote selector. The physical
outer profile has support at norm <2*rout inside the strictly smaller
actual original compact chart; hence the gate introduces no derivative
of a moving selector. Do not use the totalized log value at -I. -/
def actualCOuterCoarseChartOK : Bool := by
  classical
  exact decide (∀ e∈h.coarse, 0 < (fundamental (actualCOuterCoarseGroup h V e) 0 0).re)

def actualCOuterProductDirect (args : List (ActualOldOccupiedOuterArgument432 N M))
    (χout : ℝ→ℝ) (rout : ℝ) (z : A.used→ℝ) : ℝ :=
  if actualCOuterCoarseChartOK h V then
    (args.map (fun e=>χout (actualCOuterArgumentNorm A h L V z e/rout))).prod
  else 0

theorem actualCOuterProductDirectOne (args : List (ActualOldOccupiedOuterArgument432 N M))
    (χout : ℝ→ℝ) (rout : ℝ) (z : A.used→ℝ) (hr : 0<rout)
    (hc : actualCOuterCoarseChartOK h V=true)
    (hOne : ∀u∈Set.Icc 0 1,χout u=1)
    (harg : ∀e∈args,actualCOuterArgumentNorm A h L V z e≤rout) :
    actualCOuterProductDirect A h L V args χout rout z=1 := by
  unfold actualCOuterProductDirect
  simp only [hc,if_true]
  apply List.prod_eq_one
  intro u hu
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hu
  apply hOne
  exact ⟨div_nonneg (Real.sqrt_nonneg _) hr.le,(div_le_one hr).2 (harg e he)⟩

/-- A nonzero complete outer product really forces the positive
coarse branch and every registered actual radius strictly inside
2*rout. This uses the original χout support, not a fitted value. -/
theorem actualCOuterNonzero_support (args : List (ActualOldOccupiedOuterArgument432 N M))
    (χout : ℝ→ℝ) (rout : ℝ) (z : A.used→ℝ) (hr : 0<rout)
    (hZero : ∀u,2≤u→χout u=0)
    (hn : actualCOuterProductDirect A h L V args χout rout z≠0) :
    actualCOuterCoarseChartOK h V=true ∧
      ∀ e∈args,actualCOuterArgumentNorm A h L V z e<2*rout := by
  classical
  have hc : actualCOuterCoarseChartOK h V=true := by
    cases hh : actualCOuterCoarseChartOK h V
    · simp [actualCOuterProductDirect,hh] at hn
    · rfl
  refine ⟨hc,?_⟩
  intro e he
  by_contra hh
  have hz : χout (actualCOuterArgumentNorm A h L V z e/rout)=0 :=
    hZero _ ((le_div_iff₀ hr).mpr (le_of_not_gt hh))
  have hmem : (0:ℝ)∈args.map (fun e=>χout (actualCOuterArgumentNorm A h L V z e/rout)) :=
    List.mem_map.mpr ⟨e,he,hz⟩
  have helper (xs : List ℝ) (hx : 0∈xs) : xs.prod=0 := by
    induction xs with
    | nil => simp at hx
    | cons x xs ih =>
      rcases List.mem_cons.mp hx with h0|ht
      · simp [h0]
      · simp [ih ht]
  exact hn (by simpa [actualCOuterProductDirect,hc] using helper _ hmem)

/-- Exact original imported numerical outer argument equality on its
positive chart is a real legacy source receipt. This theorem makes
explicit what is needed to identify the direct fresh coordinate
formula with the actual tracked old outer-product callback, without
recreating the missing original axial alias declaration. -/
theorem actualCOuterProductLegacyEq (args : List (ActualOldOccupiedOuterArgument432 N M))
    (χout : ℝ→ℝ) (rout : ℝ) (z : A.used→ℝ)
    (hc : actualCOuterCoarseChartOK h V=true)
    (harg : ∀e∈args,actualCOuterArgumentValue A h L V z e =
      actualOldOccupiedOuterArgumentValue432 h L V (actualCOuterHeldA A z) e) :
    actualCOuterProductDirect A h L V args χout rout z=
      actualOldOccupiedOuterProduct432 h L V (actualCOuterHeldA A z) args χout rout := by
  unfold actualCOuterProductDirect actualOldOccupiedOuterProduct432
  simp only [hc,if_true]
  congr 1
  apply List.map_congr_left
  intro e he
  unfold actualCOuterArgumentNorm actualOldOccupiedOuterArgNorm432
  rw [harg e he]

/-- Direct unmasked fresh analytic fields, matching the original
physical b/a fill from the tracked axial unmasked source. These are
used only when the complete original outer product is nonzero and
original short chart is admitted; outside the hull use identity/zero. -/
def actualCOuterFilledCoarse : Config M.val :=
  fun e=>if e∈h.coarse then actualFrameExpGroup (actualCOuterCoarseLog h V e) else 1

def actualCOuterFilledFine (z : A.used→ℝ) : Config N.val :=
  fun e=>actualFrameExpGroup (fun c=>if e∈h.fine then actualCOuterRotatedFineA A h L V z e c else 0)*
    centeredReplica L (actualCOuterFilledCoarse h V) e

/-- Exact original numerical C unit, no extra β in C2. The original
C3/C4 based alias binding is retained; no imported numerical read
is replaced by an unrelated scalar fit. -/
def actualCOuterUnitValue (R : ActualCScalarRecord N) (U : Paper.GaugeField N) : ℂ :=
  match R with
  | .inl r => actualOldLoopC2Value432 r U
  | .inr (.inl r) => actualOldPriorC3UnitValue432 r U
  | .inr (.inr r) => actualOldPriorC4UnitValue432 r U

def actualCOuterExponentScale (R : ActualCScalarRecord N) (β : ℂ) : ℂ :=
  match R with
  | .inl _ => -1
  | .inr _ => -β

/-- One actual zero-safe original C exponent before its radial Taylor
and one Mayer. The caller selects this ONLY on the genuine actual
short branch. All original H/protected profile choices are already
part of the same numbered label; no duplicate average here. -/
def actualCProtectedShortExponent (R : ActualCScalarRecord N) (β : ℂ)
    (profile : ActualCProtectedProfileArgs A h)
    (χout : ℝ→ℝ) (rout : ℝ) (z : A.used→ℝ) : ℂ :=
  let outer := actualCOuterProductDirect A h L V profile.args χout rout z
  if outer=0 then 0 else actualCOuterExponentScale R β*(outer:ℂ)*
    actualCOuterUnitValue R (actualNativeFieldToPaper N A.cut (actualCOuterFilledFine A h L V z))

end Step17Source.Occupied.ExplicitRawC234Jan02
