import OriginalActualNativeCanonicalLiftPath851
import OriginalActualNativeSignedPathStokes948
import ActualChronologicalSelectedPostWickPaths432

/-! Actual compatible occupied output graph/closed scalar path
price is the signed FLAT-SUBTRACTED GROUP, not the raw absolute
sum of two cancelling branches. Each group uses its literal
lifted displacement on the cover and its common canonical
physical colour transport; full transport reads retained. Finite
truncation identity includes any not-yet-zero flat tail. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open Matrix
open scoped BigOperators Matrix

variable {n:ℕ}[NeZero n]
/-- Physical output root, lifted displacement and spin pair. The
canonical route is not selected by minimal periodic distance.
Any AP sign is the common lifted sign already in the raw/flat
spin coefficient (do not apply it a second time). -/
structure ActualGraphLiftGroup (n:ℕ) where
  root:Site n
  lift:LiftVector
  spinIn spinOut:Fin 4

def actualGraphLiftEndpoint (g:ActualGraphLiftGroup n):Site n:=
  endSigned g.root (canonicalRoute g.lift)

def actualGraphCommonColourTransport (U:Config n)(g:ActualGraphLiftGroup n):Matrix (Fin 3) (Fin 3) ℂ:=
  adMatrix (signedTransport U g.root (canonicalRoute g.lift))

variable {Path:ActualGraphLiftGroup n→Type*}[∀g,Fintype (Path g)]

/-- Subtract the flat coefficient in a COMMON physical route before
absolute value, retaining both path/group reads as this one actual
coefficient label. Every p is the original distinct path summand
with the prescribed lift, not a sign-and-magnitude duplicated key. -/
def actualGroupedGraphDifference (U:Config n)
    (raw flat:∀g:ActualGraphLiftGroup n,Path g→Matrix (Fin 3) (Fin 3) ℂ)
    (g:ActualGraphLiftGroup n)(p:Path g):Matrix (Fin 3) (Fin 3) ℂ:=
  raw g p-flat g p*actualGraphCommonColourTransport U g

/-- Exact finite identity even if the flat sum has not yet vanished
because of an actual finite truncation. The remainder is explicit. -/
theorem actualGroupedGraphDifference_sum (U:Config n)
    (raw flat:∀g:ActualGraphLiftGroup n,Path g→Matrix (Fin 3) (Fin 3) ℂ)
    (g:ActualGraphLiftGroup n):
    (∑p:Path g,actualGroupedGraphDifference U raw flat g p)=
      (∑p:Path g,raw g p)-(∑p:Path g,flat g p)*actualGraphCommonColourTransport U g:=by
  simp [actualGroupedGraphDifference,Finset.sum_sub_distrib,Finset.sum_mul]

/-- Exact unchanged graph when the ACTUAL complete lifted flat graph
is zero per displacement. This is the original free-symbol identity
on the cover; it must not be inferred merely from one torus or
from a raw truncated path list. -/
theorem actualGroupedGraphDifference_complete (U:Config n)
    (raw flat:∀g:ActualGraphLiftGroup n,Path g→Matrix (Fin 3) (Fin 3) ℂ)
    (g:ActualGraphLiftGroup n)
    (hFlat:(∑p:Path g,flat g p)=0):
    (∑p:Path g,actualGroupedGraphDifference U raw flat g p)=∑p:Path g,raw g p:=by
  rw [actualGroupedGraphDifference_sum,hFlat,zero_mul,sub_zero]

/-- Canonical subtracting branch carries its OWN actual positive
stored-link reads, including predecessor for an inverse step.
Union these with the original path reads in the same grouped
coefficient's physical support. -/
def actualGraphRouteReads (x:Site n):List Step→List (Link n)
  | []=>[]
  | s::p=>(match s with
      | .inl j=>(x,j)
      | .inr j=>(retreat x j,j))::actualGraphRouteReads (stepEnd x s) p

def actualGroupedGraphReads (rawReads:∀g:ActualGraphLiftGroup n,Path g→List (Link n))
    (g:ActualGraphLiftGroup n)(p:Path g):List (Link n):=
  rawReads g p++actualGraphRouteReads g.root (canonicalRoute g.lift)

theorem actualGraphRouteTransport_agree (U V:Config n)(x:Site n)(p:List Step)
    (h:∀e∈actualGraphRouteReads x p,U e=V e):
    signedTransport U x p=signedTransport V x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rw [signedTransport,signedTransport,ih]
    · congr 1
      cases s with
      | inl j=>exact h _ (by simp [actualGraphRouteReads])
      | inr j=>
        change (U (retreat x j,j))⁻¹=(V (retreat x j,j))⁻¹
        rw [h _ (by simp [actualGraphRouteReads])]
    · intro e he
      exact h e (by simp [actualGraphRouteReads,he])

theorem actualGroupedGraphReads_agree (U V:Config n)
    (raw:Config n→∀g:ActualGraphLiftGroup n,Path g→Matrix (Fin 3) (Fin 3) ℂ)
    (flat:∀g:ActualGraphLiftGroup n,Path g→Matrix (Fin 3) (Fin 3) ℂ)
    (rawReads:∀g:ActualGraphLiftGroup n,Path g→List (Link n))
    (g:ActualGraphLiftGroup n)(p:Path g)
    (hRaw:(∀e∈rawReads g p,U e=V e)→raw U g p=raw V g p)
    (h:∀e∈actualGroupedGraphReads rawReads g p,U e=V e):
    actualGroupedGraphDifference U (raw U) flat g p=
      actualGroupedGraphDifference V (raw V) flat g p:=by
  unfold actualGroupedGraphDifference actualGraphCommonColourTransport
  rw [hRaw (fun e he=>h e (List.mem_append_left _ he)),
    actualGraphRouteTransport_agree U V g.root (canonicalRoute g.lift)
      (fun e he=>h e (List.mem_append_right _ he))]

/-- Actual per-root closed scalar path: flat part is the ORIGINAL
extracted numerical scalar. No cyclic identity on a fixed rooted
trace and no second volume divisor. -/
def actualGroupedClosedScalarDifference {P:Type*}
    (raw flat:P→ℂ)(p:P):ℂ:=raw p-flat p

theorem actualGroupedClosedScalarSum {P:Type*}[Fintype P](raw flat:P→ℂ):
    (∑p,actualGroupedClosedScalarDifference raw flat p)+(∑p,flat p)=∑p,raw p:=by
  simp [actualGroupedClosedScalarDifference,Finset.sum_sub_distrib]

/-- The graph flat zero identity is at ZERO TRIAL WAVE. At nonzero
wave keep the literal difference from zero wave as a separate
small actual insertion; never subtract its flat value as though
that entire trial graph had zero free symbol. Here wave is not
the selected Gaussian coordinate. -/
def actualGraphWaveInsertion
    (rawWave rawZero:∀g:ActualGraphLiftGroup n,Path g→Matrix (Fin 3) (Fin 3) ℂ)
    (g:ActualGraphLiftGroup n)(p:Path g):Matrix (Fin 3) (Fin 3) ℂ:=
  rawWave g p-rawZero g p

theorem actualCompleteGroupedGraphAtWave (U:Config n)
    (rawWave rawZero flatZero:∀g:ActualGraphLiftGroup n,Path g→Matrix (Fin 3) (Fin 3) ℂ)
    (g:ActualGraphLiftGroup n)(hFlatZero:(∑p:Path g,flatZero g p)=0):
    (∑p:Path g,actualGroupedGraphDifference U rawZero flatZero g p+
      actualGraphWaveInsertion rawWave rawZero g p)=∑p:Path g,rawWave g p:=by
  rw [Finset.sum_add_distrib,actualGroupedGraphDifference_complete U rawZero flatZero g hFlatZero]
  simp [actualGraphWaveInsertion,Finset.sum_sub_distrib]

/-- Literal positive scalar sign of original Mixed(1)/Integrand(1).
The actual unit clipped action includes its classical correction
and is unscaled (NO extra inverse coupling). The new coupling has
opposite exponential, by the same original +u_f shift. -/
def actualMixedZeroWaveScalar (Iout Iin logLambda0 logLambdaFlat uf unitClippedAction:ℂ):ℂ:=
  Iout-Iin+logLambda0-logLambdaFlat+uf*unitClippedAction

def actualScalarWaveInsertion (logLambdaWave logLambda0:ℂ):ℂ:=
  logLambdaWave-logLambda0

theorem actualMixedScalarLedger (Iout Iin logLambdaWave logLambda0 logLambdaFlat
    uf unitClippedAction:ℂ):
    actualMixedZeroWaveScalar Iout Iin logLambda0 logLambdaFlat uf unitClippedAction+
      actualScalarWaveInsertion logLambdaWave logLambda0+
      logLambdaFlat-uf*unitClippedAction=Iout-Iin+logLambdaWave:=by
  unfold actualMixedZeroWaveScalar actualScalarWaveInsertion
  ring

/-- This source equality records the true coefficient shift; it is
not an assertion of analyticity of logLambda or a chosen branch.
Use actual compatible chart analytic series, real branch at zero. -/
theorem actualMixedScalarExponentialLedger (Iout Iin logLambdaWave logLambda0 logLambdaFlat
    uf unitClippedAction:ℂ):
    Complex.exp (actualMixedZeroWaveScalar Iout Iin logLambda0 logLambdaFlat uf unitClippedAction)*
      Complex.exp (actualScalarWaveInsertion logLambdaWave logLambda0)*
      Complex.exp logLambdaFlat*Complex.exp (-uf*unitClippedAction)=
      Complex.exp (Iout-Iin+logLambdaWave):=by
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  simpa [sub_eq_add_neg] using actualMixedScalarLedger Iout Iin logLambdaWave logLambda0 logLambdaFlat uf unitClippedAction

section ActualPhysicalSlotTable
open Paper.ActualAuthorGeneratedExteriorRead432
open Step17Source.Occupied.Reindex
open OriginalActualCompletePathMatrix948
variable (N:ℕ+)(cut:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {P:ActualGraphLiftGroup N.val→Type*}[∀g,Fintype (P g)]
variable (groups:Finset (ActualGraphLiftGroup N.val))

/-- Actual author slot ↔ physical original all-AP spin/color slot;
same seam cut and exact finite coordinate equivalence. -/
def actualGraphNativeSlot (i:Paper.ActualAuthorGeneratedExteriorRead432.Slot N):
    XuGap.ActualFiniteSU2OverlapU01.Slot N.val:=
  (Step17Source.Occupied.Reindex.slotEquiv N cut).symm
    ((Paper.ActualAuthorGeneratedExteriorRead432.slotEquiv N).symm i)

def actualGraphGroupMeets (g:ActualGraphLiftGroup N.val)
    (i j:Paper.ActualAuthorGeneratedExteriorRead432.Slot N):Prop:=
  let a:=actualGraphNativeSlot N cut i
  let b:=actualGraphNativeSlot N cut j
  g.root=a.1 ∧ actualGraphLiftEndpoint g=b.1 ∧ g.spinIn=a.2.1 ∧ g.spinOut=b.2.1

/-- Distinct lifted displacements with same periodic endpoint remain
distinct actual path keys. Colour is a matrix entry of the single
grouped raw-minus-flat numerical path, not another route. -/
abbrev ActualGroupedSlotPath (i j:Paper.ActualAuthorGeneratedExteriorRead432.Slot N):=
  {p:(Σ g:groups,P g.1)//actualGraphGroupMeets N cut p.1.1 i j}

def actualGroupedGraphPathMatrix (U:Config N.val)
    (raw flat:∀g:ActualGraphLiftGroup N.val,P g→Matrix (Fin 3) (Fin 3) ℂ)
    (weight:∀g:ActualGraphLiftGroup N.val,P g→ℝ)
    (hw:∀g p,0≤weight g p):PathMatrix
      (Paper.ActualAuthorGeneratedExteriorRead432.Slot N)
      (Paper.ActualAuthorGeneratedExteriorRead432.Slot N) where
  Path:=ActualGroupedSlotPath N cut groups
  finite i j:=by
    classical
    infer_instance
  coef i j p:=actualGroupedGraphDifference U raw flat p.1.1.1 p.1.2
    (actualGraphNativeSlot N cut i).2.2 (actualGraphNativeSlot N cut j).2.2
  weight _ _ p:=weight p.1.1.1 p.1.2
  weight_nonneg _ _ p:=hw _ _

/-- Same literal path support of the numeric grouped PathMatrix
coefficient. The common subtracting canonical route is included
before the projected component graph and held support table. -/
def actualGroupedSlotPathReads
    (rawReads:∀g:ActualGraphLiftGroup N.val,P g→List (Link N.val))
    (i j:Paper.ActualAuthorGeneratedExteriorRead432.Slot N)
    (p:ActualGroupedSlotPath N cut groups (P:=P) i j):List (Link N.val):=
  actualGroupedGraphReads rawReads p.1.1.1 p.1.2

/-- Finite literal periodic reindex of the grouped lifted signed
matrix. No sum over possible shortest paths or over AP signs. -/
theorem actualGroupedGraphPathMatrix_signed (U:Config N.val)
    (raw flat:∀g:ActualGraphLiftGroup N.val,P g→Matrix (Fin 3) (Fin 3) ℂ)
    (weight:∀g:ActualGraphLiftGroup N.val,P g→ℝ)
    (hw:∀g p,0≤weight g p)
    (hflat:∀g∈groups,(∑p:P g,flat g p)=0)
    (i j:Paper.ActualAuthorGeneratedExteriorRead432.Slot N):
    signed (actualGroupedGraphPathMatrix N cut groups U raw flat weight hw) i j=
      ∑g:groups,if actualGraphGroupMeets N cut g.1 i j then
        (∑p:P g.1,raw g.1 p) (actualGraphNativeSlot N cut i).2.2
          (actualGraphNativeSlot N cut j).2.2 else 0:=by
  classical
  unfold signed actualGroupedGraphPathMatrix
  rw [Fintype.sum_subtype]
  simp only [Fintype.sum_sigma,Finset.sum_ite_irrel,Finset.sum_const_zero]
  apply Finset.sum_congr rfl
  intro g _
  split
  · rw [←Matrix.sum_apply,actualGroupedGraphDifference_complete U raw flat g.1 (hflat _ g.2)]
  · rfl

end ActualPhysicalSlotTable

section ActualClosedRootTable
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
variable (N:ℕ+)
variable {Root:Type*}[Fintype Root]
variable {T:Root→Type*}[∀r,Fintype (T r)]

/-- Keep literal scalar ancestry, including the sign of the occupied
exponent. A gauge-unit-action root is NOT an extra inverse-coupling
row. Wave difference is its own additive path. -/
inductive ActualMixedScalarPathKind
  | outDress | inDress | compressionZeroWave | unitCompensation | waveDifference
  deriving DecidableEq

def actualMixedScalarPathSign : ActualMixedScalarPathKind→ℂ
  | .inDress=>-1
  | _=>1

/-- Root map is the actual contour diagonal or original gauge scalar
root assignment. If a scalar coefficient has already summed spin/
color, assign it to ONE fixed slot of its physical site, not to all
12 spin-colour coordinates. Thus this bank retains one root/path
without a repeated-volume factor. -/
variable (anchor:Root→Paper.ActualAuthorGeneratedExteriorRead432.Slot N)
variable (kind:Root→ActualMixedScalarPathKind)

def actualMixedRootDifference
    (raw flat:∀r:Root,T r→ℂ)(r:Root)(p:T r):ℂ:=
  actualMixedScalarPathSign (kind r)*
    (if kind r=.waveDifference then raw r p else raw r p-flat r p)

/-- Wave difference raw is already logLambda_wave−logLambda_zero
at the same chart. No second flat subtraction on that insertion.
UnitCompensation coefficient already includes the actual +u_f
clipped unit action (with both classical corrections), unscaled. -/
def actualClosedRootPathMatrix (raw flat:∀r:Root,T r→ℂ)
    (weight:∀r:Root,T r→ℝ)(hw:∀r p,0≤weight r p):PathMatrix
      (Paper.ActualAuthorGeneratedExteriorRead432.Slot N)
      (Paper.ActualAuthorGeneratedExteriorRead432.Slot N) where
  Path i j:={a:(Σr:Root,T r)//i=j ∧ anchor a.1=i}
  finite i j:=by classical infer_instance
  coef _ _ p:=actualMixedRootDifference kind raw flat p.1.1 p.1.2
  weight _ _ p:=weight p.1.1 p.1.2
  weight_nonneg _ _ p:=hw _ _

theorem actualClosedRootPathMatrix_trace (raw flat:∀r:Root,T r→ℂ)
    (weight:∀r:Root,T r→ℝ)(hw:∀r p,0≤weight r p):
    Matrix.trace (signed (actualClosedRootPathMatrix N anchor kind raw flat weight hw))=
      ∑r:Root,∑p:T r,actualMixedRootDifference kind raw flat r p:=by
  classical
  unfold Matrix.trace signed actualClosedRootPathMatrix
  simp_rw [Fintype.sum_subtype,Fintype.sum_sigma]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (anchor r)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

end ActualClosedRootTable

section ActualTruncationCompletion
open Filter
open scoped Topology
variable {Q:Type*} [DecidableEq Q]

/-- Uniform compact colour transport entry bound, from the true
adjoint unitary identity (not an assumed norm of a guessed path). -/
theorem actualGraphTransportEntryCap (U:Config n)(g:ActualGraphLiftGroup n)(a b:Fin 3):
    ‖actualGraphCommonColourTransport U g a b‖≤1:=by
  let q:=signedTransport U g.root (canonicalRoute g.lift)
  have hu:=congrArg (fun A:Matrix (Fin 3) (Fin 3) ℂ=>(A a a).re) (adjoint_unitaryR q)
  simp [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,adMatrix,Fin.sum_univ_three] at hu
  change ‖(adjColor q a b:ℂ)‖≤1
  rw [Complex.norm_real]
  fin_cases b <;> nlinarith [sq_nonneg (adjColor q a 0),sq_nonneg (adjColor q a 1),
      sq_nonneg (adjColor q a 2),abs_nonneg (adjColor q a 0),abs_nonneg (adjColor q a 1),
      abs_nonneg (adjColor q a 2),sq_abs (adjColor q a 0),sq_abs (adjColor q a 1),sq_abs (adjColor q a 2)]

/-- Finite actual cut discrepancy of the signed graph is bounded by
the residual flat row sum on each lift; the physical canonical
transport cannot enlarge a colour coefficient beyond one. -/
theorem actualFlatTailTransportPrice (U:Config n)(g:ActualGraphLiftGroup n)
    (flatTail:Matrix (Fin 3) (Fin 3) ℂ)(a b:Fin 3):
    ‖(flatTail*actualGraphCommonColourTransport U g) a b‖≤
      ∑c:Fin 3,‖flatTail a c‖:=by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro c _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (actualGraphTransportEntryCap U g c b)

/-- Complete actual per-lift coefficient series: finite partial
groups need NOT be exactly flat-zero. When the original complete
raw series and free zero flat series converge, the actual grouped
difference converges to that SAME physical raw coefficient. -/
theorem actualGroupedLiftCutCompletion (U:Config n)(g:ActualGraphLiftGroup n)
    (cut:ℕ→Finset Q)(raw flat:Q→Matrix (Fin 3) (Fin 3) ℂ)
    (R:Matrix (Fin 3) (Fin 3) ℂ)
    (hRaw:Tendsto (fun k=>∑p∈cut k,raw p) atTop (𝓝 R))
    (hFlat:Tendsto (fun k=>∑p∈cut k,flat p) atTop (𝓝 0)):
    Tendsto (fun k=>∑p∈cut k,raw p-flat p*actualGraphCommonColourTransport U g) atTop (𝓝 R):=by
  simp_rw [Finset.sum_sub_distrib,Finset.sum_mul]
  simpa using hRaw.sub (hFlat.mul_const (actualGraphCommonColourTransport U g))

/-- Rooted scalar absolute completion retains the ORIGINAL flat
constant; no imposed cancellation at a fixed root. -/
theorem actualClosedScalarCutCompletion (cut:ℕ→Finset Q)(raw flat:Q→ℂ)
    (R F:ℂ)
    (hRaw:Tendsto (fun k=>∑p∈cut k,raw p) atTop (𝓝 R))
    (hFlat:Tendsto (fun k=>∑p∈cut k,flat p) atTop (𝓝 F)):
    Tendsto (fun k=>∑p∈cut k,actualGroupedClosedScalarDifference raw flat p) atTop (𝓝 (R-F)):=by
  simp_rw [actualGroupedClosedScalarDifference,Finset.sum_sub_distrib]
  exact hRaw.sub hFlat

end ActualTruncationCompletion

end Step17Source.Occupied.Marked
