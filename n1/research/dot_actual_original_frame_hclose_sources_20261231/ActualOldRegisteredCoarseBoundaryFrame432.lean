import ActualOldRegisteredCoarseBoundaryChord432
import OriginalActualNativeAdditiveAxialCurl851

/-! Literal cyclic coarse four-vertex frame roster and true
stored positive predictor bound. Negative last two edges
exchange endpoints and invert, so use the SAME common frame
and actual positive stored Q; no separately chosen inverse
sample or mean. Supplies exact hPred of actual hBox. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualCoarseBoxChord851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualAffectedCoarseBoxPrice851
open scoped BigOperators
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val

def actualOldCoarseBoundaryVertex432(f:C):Fin 4→Site M.val:=
  ![f.1,advance f.1 (orderedFaceAxis f.2 0),
    advance (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1),
    advance f.1 (orderedFaceAxis f.2 1)]

def actualOldCoarseBoundaryFrame432(c:C→Site M.val→SU2)(f:C)(i:Fin 4):SU2:=
  c f (actualOldCoarseBoundaryVertex432 f i)

theorem actualOldCoarseBoundaryFrameRead432(c:C→Site M.val→SU2)(Q:Config M.val)(f:C)(i:Fin 4):
    chord ((actualOldCoarseBoundaryFrame432 c f i)⁻¹*
      actualOldCoarseBoundaryValue432 Q f i*actualOldCoarseBoundaryFrame432 c f (i+1))=
    let b:=actualOldCoarseBoundaryRead432 f i
    chord ((c f b.1)⁻¹*Q b*c f (advance b.1 b.2)):=by
  fin_cases i
  · simp [actualOldCoarseBoundaryFrame432,actualOldCoarseBoundaryVertex432,
      actualOldCoarseBoundaryValue432,actualOldCoarseBoundaryRead432]
  · simp [actualOldCoarseBoundaryFrame432,actualOldCoarseBoundaryVertex432,
      actualOldCoarseBoundaryValue432,actualOldCoarseBoundaryRead432]
  · simp only [actualOldCoarseBoundaryFrame432,actualOldCoarseBoundaryVertex432,
      actualOldCoarseBoundaryValue432,actualOldCoarseBoundaryRead432]
    rw [advance_comm]
    rw [show (c f (advance (advance f.1 (orderedFaceAxis f.2 1))
      (orderedFaceAxis f.2 0)))⁻¹* (Q (advance f.1 (orderedFaceAxis f.2 1),orderedFaceAxis f.2 0))⁻¹*
        c f (advance f.1 (orderedFaceAxis f.2 1))=
      ((c f (advance f.1 (orderedFaceAxis f.2 1)))⁻¹*
        Q (advance f.1 (orderedFaceAxis f.2 1),orderedFaceAxis f.2 0)*
        c f (advance (advance f.1 (orderedFaceAxis f.2 1)) (orderedFaceAxis f.2 0)))⁻¹ by group,
      nativeChordInv]
  · simp only [actualOldCoarseBoundaryFrame432,actualOldCoarseBoundaryVertex432,
      actualOldCoarseBoundaryValue432,actualOldCoarseBoundaryRead432]
    rw [show (c f (advance f.1 (orderedFaceAxis f.2 1)))⁻¹*(Q (f.1,orderedFaceAxis f.2 1))⁻¹*c f f.1=
      ((c f f.1)⁻¹*Q (f.1,orderedFaceAxis f.2 1)*c f (advance f.1 (orderedFaceAxis f.2 1)))⁻¹ by group,
      nativeChordInv]

/-- Original (10.5) physical bound when the same actual common
frame c_f prices each positive stored predictor on this true
Box. Actual (10.2)/(10.3) gives this with k=4 K_J L^-2.
No independent raw group assumption outside this physical input. -/
theorem actualOldRegisteredCoarseBoxFromPositiveQ432
    {n:ℕ}[NeZero n]
    (X:Input (n:=n)(m:=M.val)(F:=RegisteredFace n)(B:=B)(C:=C)(K:=RegisteredComplement M.val))
    (hShape:∀q,X.cx q=q.1 ∧ X.cμ q=orderedFaceAxis q.2 0 ∧ X.cν q=orderedFaceAxis q.2 1)
    (hBond:∀b,X.bond b=b)
    (hM:2≤M.val)(cut:Paper.Lattice M)
    (box:C→Finset (RegisteredFace n))(k:ℝ)
    (c:C→Site M.val→SU2)
    (hPos:∀f b,b∈actualOldCoarseBoundarySet432 f→
      chord ((c f b.1)⁻¹*X.Q b*c f (advance b.1 b.2))≤
         (∑p∈box f,k*chord (X.fineGroup p))/4):
    ∀z:C×Fin 3,chord (X.coarseGroup z.1)≤
      fineBoxValue X box k z+noiseBoxValue X actualOldCoarseBoundarySet432 z:=by
  apply actualOldRegisteredCoarseBoxChord432 X hShape hBond hM cut box k
    (actualOldCoarseBoundaryFrame432 c)
  intro f i
  rw [actualOldCoarseBoundaryFrameRead432 c X.Q f i]
  exact hPos f (actualOldCoarseBoundaryRead432 f i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

end Step17Source.Occupied.Marked
