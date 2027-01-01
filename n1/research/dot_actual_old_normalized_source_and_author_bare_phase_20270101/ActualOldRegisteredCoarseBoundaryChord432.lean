import ActualOldSignedPhysicalFaceIncident432
import ActualOldSharpNativeFaceCountCovariance432
import OriginalActualCoarseBoxChord851
import OriginalActualAffectedCoarseBoxPrice851

/-! Literal actual positive coarse face's stored boundary reads,
with true reversed predecessor factors on the third/fourth
edges. One actual raw W, one actual tagged raw Q(U), not a
copy of the predictor on Ubar. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualCoarseBoxChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualAffectedCoarseBoxPrice851
open scoped BigOperators Matrix
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val

/-- Four actual ordered reads of positive face: the last two
are stored positive links at the true predecessor, used inverse. -/
def actualOldCoarseBoundaryRead432 (f:C):Fin 4→B:=
  ![(f.1,orderedFaceAxis f.2 0),
    (advance f.1 (orderedFaceAxis f.2 0),orderedFaceAxis f.2 1),
    (advance f.1 (orderedFaceAxis f.2 1),orderedFaceAxis f.2 0),
    (f.1,orderedFaceAxis f.2 1)]

def actualOldCoarseBoundarySet432(f:C):Finset B:=
  Finset.univ.image (actualOldCoarseBoundaryRead432 f)

def actualOldCoarseBoundaryValue432 (U:Config M.val)(f:C)(i:Fin 4):SU2:=
  if i.val<2 then U (actualOldCoarseBoundaryRead432 f i)
  else (U (actualOldCoarseBoundaryRead432 f i))⁻¹

theorem actualOldCoarseBoundaryProduct432(U:Config M.val)(f:C):
    let A:=actualOldCoarseBoundaryValue432 U f
    A 0*A 1*A 2*A 3=plaquetteGroup U f.1
      (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1):=by
  simp [actualOldCoarseBoundaryValue432,actualOldCoarseBoundaryRead432,plaquetteGroup]

/-- Relative reversed link has exactly the same chord as
the true positive stored raw noise (conjugated inverse). -/
theorem actualOldReverseNoiseChord432(a b:SU2):
    chord (a⁻¹*b)=chord (a*b⁻¹):=by
  have h:a⁻¹*b=a⁻¹*(a*b⁻¹)⁻¹*(a⁻¹)⁻¹:=by group
  rw [h,nativeChordConjugate,nativeChordInv]

theorem actualOldCoarseBoundaryNoiseRead432(V Q:Config M.val)(f:C)(i:Fin 4):
    chord (actualOldCoarseBoundaryValue432 V f i*
      (actualOldCoarseBoundaryValue432 Q f i)⁻¹)=
    chord (V (actualOldCoarseBoundaryRead432 f i)*(Q (actualOldCoarseBoundaryRead432 f i))⁻¹):=by
  unfold actualOldCoarseBoundaryValue432
  split <;> simp [actualOldReverseNoiseChord432]

/-- Original coarse period is at least two (actual old even
period). Thus an increment in any direction is not identity,
including wrap at the final site. -/
theorem actualOldCoarseAdvanceNe432(hM:2≤M.val)(cut:Paper.Lattice M)(x:Site M.val)(i:Fin 4):
    advance x i≠x:=by
  intro h
  have hh:=actualOldNativePositiveStep432 cut x i
  rw [h] at hh
  have he:siteEquiv M cut x+Paper.unitStep i=siteEquiv M cut x:=
    (Equiv.symm_apply_eq _).mp hh
  have hz:((1:ℕ):ZMod M.val)=0:=by
    have hcoord:=congrFun he i
    simp [Paper.unitStep] at hcoord
    exact add_left_cancel (show (siteEquiv M cut x) i+1=(siteEquiv M cut x) i+0 by simpa using hcoord)
  have hm:=ZMod.natCast_eq_zero_iff.mp hz
  omega

theorem actualOldCoarseBoundaryReadInjective432(hM:2≤M.val)(cut:Paper.Lattice M)(f:C):
    Function.Injective (actualOldCoarseBoundaryRead432 f):=by
  have hax:orderedFaceAxis f.2 0≠orderedFaceAxis f.2 1:=
    ne_of_lt (actualOldSharpRegisteredAxesIncreasing432 f.2)
  have hn0:=actualOldCoarseAdvanceNe432 hM cut f.1 (orderedFaceAxis f.2 0)
  have hn1:=actualOldCoarseAdvanceNe432 hM cut f.1 (orderedFaceAxis f.2 1)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [actualOldCoarseBoundaryRead432,Prod.mk.injEq]

theorem actualOldCoarseBoundarySum432(hM:2≤M.val)(cut:Paper.Lattice M)(f:C)(g:B→ℝ):
    (∑ i:Fin 4,g (actualOldCoarseBoundaryRead432 f i))=
      ∑ b∈actualOldCoarseBoundarySet432 f,g b:=by
  classical
  unfold actualOldCoarseBoundarySet432
  rw [Finset.sum_image]
  exact fun _ _ _ _ h=>actualOldCoarseBoundaryReadInjective432 hM cut f h

/-- Actual (10.5) scalar per-face receiver: the genuine common
axial/frame connector estimate is its only physical input.
No independent Box magnitude, no doubling of the two inverse
stored boundaries, and no assumption Q is a weak tagged branch. -/
theorem actualOldRegisteredCoarseBoxChord432
    {n:ℕ}[NeZero n]
    (X:Input (n:=n)(m:=M.val)(F:=RegisteredFace n)(B:=B)(C:=C)(K:=RegisteredComplement M.val))
    (hShape:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
    (hBond:∀b,X.bond b=b)
    (hM:2≤M.val)(cut:Paper.Lattice M)
    (box:C→Finset (RegisteredFace n))(k:ℝ)
    (frame:C→Fin 4→SU2)
    (hPred:∀f i,chord ((frame f i)⁻¹*actualOldCoarseBoundaryValue432 X.Q f i*
      frame f (i+1))≤(∑ p∈box f,k*chord (X.fineGroup p))/4):
    ∀z:C×Fin 3,chord (X.coarseGroup z.1)≤
      fineBoxValue X box k z+noiseBoxValue X actualOldCoarseBoundarySet432 z:=by
  intro z
  let f:=z.1
  have h:=actualCoarseBox
    (actualOldCoarseBoundaryValue432 X.V f) (actualOldCoarseBoundaryValue432 X.Q f)
    (frame f) (∑ p∈box f,k*chord (X.fineGroup p)) (hPred f)
  rw [actualOldCoarseBoundaryProduct432,show
      plaquetteGroup X.V f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)=X.coarseGroup f by
      simp [Input.coarseGroup,(hShape f).1,(hShape f).2.1,(hShape f).2.2]] at h
  simp_rw [actualOldCoarseBoundaryNoiseRead432] at h
  simp_rw [←show ∀ b,chord (X.noiseGroup b)=chord (X.V b*(X.Q b)⁻¹) by
      intro b; simp [Input.noiseGroup,hBond b]] at h
  rw [actualOldCoarseBoundarySum432 hM cut] at h
  simpa [fineBoxValue,noiseBoxValue,f,add_comm] using h

end Step17Source.Occupied.Marked
