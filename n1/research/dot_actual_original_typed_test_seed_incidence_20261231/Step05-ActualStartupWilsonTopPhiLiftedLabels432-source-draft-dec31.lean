import Step05ActualStartupWilsonTopScalarFactor432
import ActualPhysicalRowMatrixRegistration432
import OriginalActualNativeCanonicalLiftPath851
import Mathlib.Tactic

/-! Actual raw hard-fine top ell factor, literal elementary wedge
D,D* labels and same total lifted cutoff. The finite Fourier identity
and strict analytic φ strip are separate original mathematical
source obligations; these definitions do not assert them. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix
open scoped BigOperators

def actualStartupTopPhiSymbol432 (c:ActualHardRowConstants)(p:HistMomentum):
    Matrix HistThree HistThree ℂ:=
  let T:=histDnext 2 p*histDnextStar 2 p
  let S:=actualPositiveContourRoot c.fineRoot.lower c.fineRoot.upper
    (fun q=>(1+(c.σfine:ℂ) • (histDnext 2 q*histDnextStar 2 q))⁻¹-
      (c.cdfine:ℂ) • (1:Matrix HistThree HistThree ℂ)) p
  (-(c.σfine:ℂ)) • ((1+(c.σfine:ℂ) • T)⁻¹*
    (S+(actualStartupTopCL432 c:ℂ) • 1)⁻¹)

/-- The exact elementary histDnext pair: one forward displacement
and one zero displacement with opposite sign at the same wedge. -/
abbrev ActualStartupD2ShiftLabel432:=Fin 4×Bool

def actualStartupD2Shift432 (q:ActualStartupD2ShiftLabel432):LiftVector:=
  fun i=>if q.2 ∧ i=q.1 then 1 else 0

def actualStartupD2Coeff432 (I:HistThree)(J:HistTwo)
    (q:ActualStartupD2ShiftLabel432):ℂ:=
  if q.1∈I.val ∧ I.val.erase q.1=J.val then
    (-1:ℂ)^((I.val.filter (fun b=>b<q.1)).card)*(if q.2 then 1 else -1)
  else 0

def actualStartupD2StarShift432 (q:ActualStartupD2ShiftLabel432):LiftVector:=
  fun i=> -actualStartupD2Shift432 q i

/-- Exact finite elementary wedge re-entry, including both zero and
forward shifts under the original positive sign convention. -/
def actualStartupD2Phase432 (p:HistMomentum)(q:ActualStartupD2ShiftLabel432):ℂ:=
  if q.2 then Complex.exp (Complex.I*p q.1) else 1

theorem actualStartupD2PhaseFactor432 (p:HistMomentum)(I:HistThree)(J:HistTwo):
    histDnext 2 p I J=
      ∑q:ActualStartupD2ShiftLabel432,
        actualStartupD2Coeff432 I J q*actualStartupD2Phase432 p q:=by
  classical
  rw [Fintype.sum_prod_type]
  unfold histDnext
  have hI:I.val=Finset.univ.filter (fun a=>a∈I.val):=by ext a;simp
  conv_lhs => rw [hI,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h:a∈I.val ∧ I.val.erase a=J.val
  · simp [actualStartupD2Coeff432,actualStartupD2Phase432,histQ,h,h.1,h.2]
    ring
  · by_cases ha':a∈I.val <;>
      simp [actualStartupD2Coeff432,actualStartupD2Phase432,histQ,h,ha'] at *

/-- Actual physical Fourier shift identity with native opposite
phase. This is a pointwise integrand equality, so no new Fourier
summability assumptions needed for the one finite shift. -/
theorem actualStartupPhysicalFourierShift432 {A B:Type}
    (F:FlatSymbol A B)(z s:LiftVector)(a:A)(b:B):
    actualPhysicalFourierCoefficient (fun p=>physicalCellPhase p s • F p)
      z a b=
    actualPhysicalFourierCoefficient F (fun i=>z i-s i) a b:=by
  unfold actualPhysicalFourierCoefficient
  congr 2
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  have hd:dotLift p (fun i=>z i-s i)=dotLift p z-dotLift p s:=by
    unfold dotLift
    push_cast
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
  simp only [Matrix.smul_apply,smul_eq_mul,physicalCellPhase]
  rw [←mul_assoc,←Complex.exp_add,hd]
  congr 2
  push_cast
  ring

/-- Literal constituent labels of ell=cl I+D*φD. The phi displacement
is determined by the same chosen total lift z, not periodically
replaced by a shortest representative. -/
abbrev ActualStartupEllFactorLabel432:=
  HistThree×HistThree×ActualStartupD2ShiftLabel432×ActualStartupD2ShiftLabel432

def actualStartupEllPhiLift432 (z:LiftVector)(q:ActualStartupEllFactorLabel432):
    LiftVector:=fun i=>z i-actualStartupD2StarShift432 q.2.2.1 i-
      actualStartupD2Shift432 q.2.2.2 i

def actualStartupEllFactorScalar432 (c:ActualHardRowConstants)
    (z:LiftVector)(a b:HistTwo)(q:ActualStartupEllFactorLabel432):ℝ:=
  (actualStartupD2Coeff432 q.1 a q.2.2.1).re*
    actualPhysicalFourierCoefficient
      (restrictActualRealMomentum (actualStartupTopPhiSymbol432 c))
      (actualStartupEllPhiLift432 z q) q.1 q.2.1*
    (actualStartupD2Coeff432 q.2.1 b q.2.2.2).re

/-- Actual scalar full-lift coefficient identity target, NOT proven
by the syntax of the finite labels. Physical Fourier spectral
identity supplies this exact equation per z. -/
def actualStartupEllLiftMatched432 (c:ActualHardRowConstants):Prop:=
  ∀z:LiftVector,∀a b:HistTwo,
    actualPhysicalFourierCoefficient
      (restrictActualRealMomentum (actualHardFineEllPhysical c)) z a b=
    (if z=0 ∧ a=b then actualStartupTopCL432 c else 0)+
      ∑q:ActualStartupEllFactorLabel432,actualStartupEllFactorScalar432 c z a b q

def actualStartupEllTotalCut432 (R:ℕ)(z:LiftVector):Prop:=
  (canonicalRoute z).length≤R

def actualStartupEllInteriorPhi432 (R:ℕ)(z:LiftVector)
    (q:ActualStartupEllFactorLabel432):Prop:=
  (canonicalRoute (actualStartupEllPhiLift432 z q)).length+2≤R

theorem actualStartupD2ShiftLength_le432 (q:ActualStartupD2ShiftLabel432):
    (canonicalRoute (actualStartupD2Shift432 q)).length≤1:=by
  rcases q with ⟨i,b⟩
  fin_cases i <;> cases b <;>
    norm_num [canonicalRoute_length,actualStartupD2Shift432,Fin.sum_univ_four]

theorem actualStartupD2StarShiftLength_le432 (q:ActualStartupD2ShiftLabel432):
    (canonicalRoute (actualStartupD2StarShift432 q)).length≤1:=by
  rw [canonicalRoute_length]
  simp only [actualStartupD2StarShift432,Int.natAbs_neg]
  rw [←canonicalRoute_length]
  exact actualStartupD2ShiftLength_le432 q

theorem actualStartupLiftLength_triangle432 (v w:LiftVector):
    (canonicalRoute (fun i=>v i+w i)).length≤
      (canonicalRoute v).length+(canonicalRoute w).length:=by
  simp only [canonicalRoute_length,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _=>Int.natAbs_add_le _ _

/-- Every genuine interior phi label admits ALL elementary D*
and D shift choices in the TOTAL cutoff. Conversely every retained
total cutoff has phi length≤R+2. -/
theorem actualStartupEllInteriorAllShifts432 (R:ℕ)(v:LiftVector)
    (s t:ActualStartupD2ShiftLabel432)
    (hv:(canonicalRoute v).length+2≤R):
    actualStartupEllTotalCut432 R
      (fun i=>actualStartupD2StarShift432 s i+v i+
        actualStartupD2Shift432 t i):=by
  have h1:=actualStartupLiftLength_triangle432
    (actualStartupD2StarShift432 s) v
  have h2:=actualStartupLiftLength_triangle432
    (fun i=>actualStartupD2StarShift432 s i+v i)
      (actualStartupD2Shift432 t)
  have hs:=actualStartupD2StarShiftLength_le432 s
  have ht:=actualStartupD2ShiftLength_le432 t
  unfold actualStartupEllTotalCut432
  omega

theorem actualStartupEllPhiBoundary_le432 (R:ℕ)(z:LiftVector)
    (q:ActualStartupEllFactorLabel432)(h:actualStartupEllTotalCut432 R z):
    (canonicalRoute (actualStartupEllPhiLift432 z q)).length≤R+2:=by
  let s:=actualStartupD2StarShift432 q.2.2.1
  let t:=actualStartupD2Shift432 q.2.2.2
  have h1:=actualStartupLiftLength_triangle432 z (fun i=> -s i)
  have h2:=actualStartupLiftLength_triangle432 (fun i=>z i+ -s i) (fun i=> -t i)
  have hs:(canonicalRoute (fun i=> -s i)).length≤1:=by
    simp only [canonicalRoute_length,Int.natAbs_neg]
    rw [←canonicalRoute_length]
    exact actualStartupD2StarShiftLength_le432 q.2.2.1
  have ht:(canonicalRoute (fun i=> -t i)).length≤1:=by
    simp only [canonicalRoute_length,Int.natAbs_neg]
    rw [←canonicalRoute_length]
    exact actualStartupD2ShiftLength_le432 q.2.2.2
  have he:actualStartupEllPhiLift432 z q=(fun i=>z i+ -s i+ -t i):=by
    funext i
    simp [actualStartupEllPhiLift432,s,t,sub_eq_add_neg]
  rw [he]
  unfold actualStartupEllTotalCut432 at h
  omega

/-- A native retained total label is either fully interior φ or a
literal cutoff-boundary label. No partial cube cancellation used. -/
theorem actualStartupEllCutPartition432 (R:ℕ)(z:LiftVector)
    (q:ActualStartupEllFactorLabel432)(h:actualStartupEllTotalCut432 R z):
    actualStartupEllInteriorPhi432 R z q∨
      (actualStartupEllTotalCut432 R z ∧ ¬actualStartupEllInteriorPhi432 R z q):=by
  classical
  by_cases hi:actualStartupEllInteriorPhi432 R z q
  · exact Or.inl hi
  · exact Or.inr ⟨h,hi⟩

section ActualEntry
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathEdit948
variable {n:ℕ}[NeZero n]

/-- Exact concat route on each actual factor label, including outer
D*, phi transport, inner D. Same total lift and no shortest-period
replacement. Actual selected path-exchange face guard is separate. -/
def actualStartupEllConcatRoute432 (z:LiftVector)
    (q:ActualStartupEllFactorLabel432):List Step:=
  canonicalRoute (actualStartupD2StarShift432 q.2.2.1)++
  canonicalRoute (actualStartupEllPhiLift432 z q)++
  canonicalRoute (actualStartupD2Shift432 q.2.2.2)

theorem actualStartupEllConcatSameLift432 (z:LiftVector)
    (q:ActualStartupEllFactorLabel432):
    SameLift (actualStartupEllConcatRoute432 z q) (canonicalRoute z):=by
  intro i
  have hn:signedNet (actualStartupEllConcatRoute432 z q) i=
      signedNet (canonicalRoute z) i:=by
    simp only [actualStartupEllConcatRoute432,signedNet_append,canonicalRoute_net,
      actualStartupEllPhiLift432]
    ring
  unfold signedNet at hn
  omega

/-- Same exact original finite canonical entry after finite numerical
coefficient re-entry. No path alteration or cutoff alteration yet. -/
def actualStartupEllFactoredCanonicalEntry432 (c:ActualHardRowConstants)
    (U:Config n)(R:ℕ)(x y:Site n)(a b:HistTwo)(ca cb:Fin 3):ℝ:=
  ∑u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let p:=canonicalRoute z
    if p.length≤R ∧ endSigned x p=y then
      ((if z=0 ∧ a=b then actualStartupTopCL432 c else 0)+
      ∑q:ActualStartupEllFactorLabel432,actualStartupEllFactorScalar432 c z a b q)*
        gaugeTransportEntry U x p ca cb else 0

theorem actualStartupEllFactoredCanonicalEntry_eq432 (c:ActualHardRowConstants)
    (hmatch:actualStartupEllLiftMatched432 c)
    (U:Config n)(R:ℕ)(x y:Site n)(a b:HistTwo)(ca cb:Fin 3):
    actualCanonicalGaugeCoefficient
      (restrictActualRealMomentum (actualHardFineEllPhysical c))
      U R x y a b ca cb=
      actualStartupEllFactoredCanonicalEntry432 c U R x y a b ca cb:=by
  classical
  unfold actualCanonicalGaugeCoefficient actualStartupEllFactoredCanonicalEntry432
  apply Finset.sum_congr rfl
  intro u hu
  dsimp
  rw [hmatch]

end ActualEntry

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStartupEllCutPartition432
