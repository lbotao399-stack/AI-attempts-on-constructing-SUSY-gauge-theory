import ActualOldPhysicalCloverCanonicalPlanes
import ActualOriginalCurrentSmearBinding

/-! Original supercurrent (7) S=γ(F)γ_μ X and T=Σν F_{μν}γν X,
expressed in the exact actual six canonical F planes × four spins
dictionary. The two-component conserved u is chosen by the
actual original equation-channel reading, not fitted here. -/
noncomputable section
namespace LatticeGap.FilledWeightSevenHalves
open FilledCentered
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators Matrix

/-- Exact original S and T spin coefficient vectors, in the
physical T_a curvature convention of ActualMicroscopicRowsU01. -/
def originalSVector (μ α:Fin 4):CurrentIndex→ℂ:=
  fun q=>(gammaBivector q.1.val.1 q.1.val.2*gammaSpin μ) α q.2

def originalTVector (μ α:Fin 4):CurrentIndex→ℂ:=
  fun q=>if μ=q.1.val.1 then gammaSpin q.1.val.2 α q.2
    else if μ=q.1.val.2 then -gammaSpin q.1.val.1 α q.2 else 0

def originalSTReading (u:Fin 2→ℂ)(μ α:Fin 4):CurrentIndex→ℂ:=
  fun q=>u 0*originalSVector μ α q+u 1*originalTVector μ α q

/-- The actual selected chronological inverse column, with original
physical S,T read u. It does NOT claim u is already a conserved
source; that is the exact field equation/one-step read supplier. -/
def originalSelectedST (aN ar tN tr hN hr:ℝ)
    (xs:List (Matrix CurrentIndex CurrentIndex ℂ))
    (u:Fin 2→ℂ)(μ α:Fin 4):CurrentIndex→ℂ:=
  selectedCoefficients aN ar tN tr hN hr xs (originalSTReading u μ α)

theorem originalSelectedSTPhysicalScale (aN ar tN tr hN hr:ℝ)
    (haN:0<aN)(har:0<ar)(xs:List (Matrix CurrentIndex CurrentIndex ℂ))
    (u:Fin 2→ℂ)(μ α:Fin 4):
    primaryRawCoefficients aN ar tN tr hN hr xs (originalSTReading u μ α)=
      ((aN^(1/2:ℝ):ℝ):ℂ) • originalSelectedST aN ar tN tr hN hr xs u μ α:=
  selectedCoeff_physical aN ar tN tr hN hr haN har xs _

/-- The six sorted positive planes are exactly this finite set.
No redundant ordered-16 or extra color factor in the current. -/
theorem originalPlaneUniverse:
    (Finset.univ:Finset Plane)=
      {⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
       ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩}:=by
  ext p
  rcases p with ⟨⟨i,j⟩,hp⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Exact half of the full ordered sum equals the true canonical
six-plane sum since the physical curvature and gamma antisymmetry
cancel signs. -/
theorem originalCurvatureSpinCanonical {n:ℕ}[NeZero n]
    (U:Config n)(x:Site n)(c:Fin 3):
    curvatureSpin U x c=
      ∑p:Plane,(curvatureCoord U x p.val.1 p.val.2 c:ℂ) •
        gammaBivector p.val.1 p.val.2:=by
  unfold curvatureSpin
  rw [originalPlaneUniverse]
  simp only [Fin.sum_univ_four]
  simp [oldPhysicalCurvatureDiagonal,oldPhysicalCurvatureSwap U x 0 1 c,
    oldPhysicalCurvatureSwap U x 0 2 c,oldPhysicalCurvatureSwap U x 0 3 c,
    oldPhysicalCurvatureSwap U x 1 2 c,oldPhysicalCurvatureSwap U x 1 3 c,
    oldPhysicalCurvatureSwap U x 2 3 c,oldGammaBivectorSwap 0 1,
    oldGammaBivectorSwap 0 2,oldGammaBivectorSwap 0 3,oldGammaBivectorSwap 1 2,
    oldGammaBivectorSwap 1 3,oldGammaBivectorSwap 2 3,smul_add,smul_smul] <;>
    module

theorem originalSVectorNativeRow {n:ℕ}[NeZero n]
    (U:Config n)(x:Site n)(μ α:Fin 4)(i:Slot n):
    supercurrentRow U x μ α i=
      if i.1=x then ∑p:Plane,
        (curvatureCoord U x p.val.1 p.val.2 i.2.2:ℂ)*originalSVector μ α (p,i.2.1)
      else 0:=by
  unfold supercurrentRow
  by_cases h:i.1=x <;> simp [h,originalCurvatureSpinCanonical,originalSVector,
    Finset.sum_mul,smul_mul_assoc,Matrix.sum_apply]

/-- The actual second supercurrent type from original equation (7).
No relative phase or extra factor on the ordered F_{μν} row. -/
def originalTRawRow {n:ℕ}[NeZero n] (U:Config n)(x:Site n)
    (μ α:Fin 4):Slot n→ℂ:=
  fun i=>if i.1=x then ∑ν:Fin 4,
    (curvatureCoord U x μ ν i.2.2:ℂ)*gammaSpin ν α i.2.1 else 0

theorem originalTVectorNativeRow {n:ℕ}[NeZero n]
    (U:Config n)(x:Site n)(μ α:Fin 4)(i:Slot n):
    originalTRawRow U x μ α i=
      if i.1=x then ∑p:Plane,
        (curvatureCoord U x p.val.1 p.val.2 i.2.2:ℂ)*originalTVector μ α (p,i.2.1)
      else 0:=by
  unfold originalTRawRow
  split
  · rw [originalPlaneUniverse]
    fin_cases μ <;> simp [Fin.sum_univ_four, originalTVector,
      oldPhysicalCurvatureDiagonal,
      oldPhysicalCurvatureSwap U x 0 1 i.2.2,
      oldPhysicalCurvatureSwap U x 0 2 i.2.2,
      oldPhysicalCurvatureSwap U x 0 3 i.2.2,
      oldPhysicalCurvatureSwap U x 1 2 i.2.2,
      oldPhysicalCurvatureSwap U x 1 3 i.2.2,
      oldPhysicalCurvatureSwap U x 2 3 i.2.2] <;> ring
  · rfl

/-- Exact gamma trace source, using the same physical curvature slots
as both current rows (no independent gauge or covariance). -/
def originalGammaTraceVector (α:Fin 4):CurrentIndex→ℂ:=
  fun q=>gammaBivector q.1.val.1 q.1.val.2 α q.2

theorem originalGammaTraceNativeRow {n:ℕ}[NeZero n]
    (U:Config n)(x:Site n)(α:Fin 4)(i:Slot n):
    curvatureTraceRow U x α i=
      if i.1=x then ∑p:Plane,
        (curvatureCoord U x p.val.1 p.val.2 i.2.2:ℂ)*originalGammaTraceVector α (p,i.2.1)
      else 0:=by
  unfold curvatureTraceRow
  split
  · rw [originalCurvatureSpinCanonical]
    simp [originalGammaTraceVector,Matrix.sum_apply]
  · rfl

end LatticeGap.FilledWeightSevenHalves
#print axioms LatticeGap.FilledWeightSevenHalves.originalSVectorNativeRow
