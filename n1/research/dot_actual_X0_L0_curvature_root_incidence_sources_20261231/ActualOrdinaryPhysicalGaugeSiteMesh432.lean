import ActualOrdinaryPhysicalCurlMesh432
import ActualOrdinaryJointCompletionGauge432

/-! Literal physical fine gauge gradient and its transpose on a
mesh wave. The latter uses the negative stored predecessor, not
an independently prescribed analytic adjoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N:ℕ+}

def actualOrdinaryComplexRfine432 (u:ActualJointGaugeSite432 N→ℂ):
    ActualJointFineLink432 N→ℂ:=
  fun e=>u (e.1.1,e.2)-u (e.1.1+Paper.unitStep e.1.2,e.2)

def actualOrdinaryComplexRfineTranspose432 (a:ActualJointFineLink432 N→ℂ):
    ActualJointGaugeSite432 N→ℂ:=
  fun e=>∑i:Fin 4,(a ((e.1,i),e.2)-a ((e.1-Paper.unitStep i,i),e.2))

theorem actualOrdinaryComplexRfineReal432 (u:ActualJointGaugeSite432 N→ℝ)
    (e:ActualJointFineLink432 N):
    actualOrdinaryComplexRfine432 (fun j=>(u j:ℂ)) e=
      (actualOrdinaryJointRfine432 u e:ℂ):=by
  simp [actualOrdinaryComplexRfine432,actualOrdinaryJointRfine432]

theorem actualPhysicalMeshNegativeStep432 (m:LiftVector)(c:ℤ)(x:Paper.Lattice N)(i:Fin 4):
    actualPhysicalCenteredMeshWave432 N m c (x-Paper.unitStep i)=
      actualPhysicalCenteredMeshWave432 N m c x*
        Complex.exp (-Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)):=by
  have he:x-Paper.unitStep i=actualOrdinaryPeriodicLift x (Pi.single i (-1)):=by
    funext j
    by_cases h:j=i <;> simp [actualOrdinaryPeriodicLift,Paper.unitStep,Pi.single_apply,h,Pi.sub_apply,sub_eq_add_neg]
  rw [he,actualPhysicalCenteredMeshWaveShift432]
  unfold dotLift
  simp [Pi.single_apply,neg_mul]

theorem actualOrdinaryComplexRfineMesh432 (m:LiftVector)(c:ℤ)(u:Fin 3→ℂ)
    (e:ActualJointFineLink432 N):
    let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
    actualOrdinaryComplexRfine432
      (fun j=>actualPhysicalCenteredMeshWave432 N m c j.1*u j.2) e=
      actualPhysicalCenteredMeshWave432 N m c e.1.1*(-histQ p e.1.2*u e.2):=by
  dsimp [actualOrdinaryComplexRfine432]
  rw [actualPhysicalMeshPositiveStep432]
  unfold histQ
  ring

theorem actualOrdinaryComplexRfineTransposeMesh432 (m:LiftVector)(c:ℤ)(a:Fin 4×Fin 3→ℂ)
    (e:ActualJointGaugeSite432 N):
    let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
    actualOrdinaryComplexRfineTranspose432
      (fun j=>actualPhysicalCenteredMeshWave432 N m c j.1.1*a (j.1.2,j.2)) e=
      actualPhysicalCenteredMeshWave432 N m c e.1*
        (∑i:Fin 4,-histQ (-p) i*a (i,e.2)):=by
  dsimp [actualOrdinaryComplexRfineTranspose432]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualPhysicalMeshNegativeStep432]
  unfold histQ
  simp only [Pi.neg_apply]
  ring

/-- Actual finite transpose of the stored physical gauge incidence.
There is no assumption about a Fourier adjoint. It is the unique
positive outgoing link minus its true stored incoming predecessor. -/
theorem actualOrdinaryRfineTransposeEntry432
    (a:ActualJointFineLink432 N→ℝ)(e:ActualJointGaugeSite432 N):
    ((actualOrdinaryJointRFineMatrix432 N)ᵀ *ᵥ a) e=
      ∑i:Fin 4,(a ((e.1,i),e.2)-a ((e.1-Paper.unitStep i,i),e.2)):=by
  classical
  simp only [Matrix.mulVec, dotProduct,Matrix.transpose_apply,
    actualOrdinaryJointRFineMatrix432,actualOrdinaryJointRfine432,
    actualJointPhysicalUnit432,ActualJointFineLink432,ActualStationaryLink,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [sub_mul,Finset.sum_sub_distrib]
  congr 1
  · simp
  · have hpre (x:Paper.Lattice N):x+Paper.unitStep i=e.1↔x=e.1-Paper.unitStep i:=by
      rw [eq_sub_iff_add_eq]
    simp [Prod.mk.injEq,hpre]

theorem actualOrdinaryRfineTransposeComplexRead432
    (a:ActualJointFineLink432 N→ℝ)(e:ActualJointGaugeSite432 N):
    actualOrdinaryComplexRfineTranspose432 (fun j=>(a j:ℂ)) e=
      (((actualOrdinaryJointRFineMatrix432 N)ᵀ *ᵥ a) e:ℂ):=by
  rw [actualOrdinaryRfineTransposeEntry432]
  unfold actualOrdinaryComplexRfineTranspose432
  push_cast
  rfl

/-- Same actual site completion in physical complex coordinates.
The real matrix is RfineᵀRfine+μ²I. -/
def actualOrdinaryComplexSiteG432 (step:ActualOrdinaryHistoryStep)
    (u:ActualJointGaugeSite432 N→ℂ):ActualJointGaugeSite432 N→ℂ:=
  fun e=>actualOrdinaryComplexRfineTranspose432 (actualOrdinaryComplexRfine432 u) e+
    (1/(step.L:ℂ))^2*u e

def actualOrdinaryGaugeSiteSymbol432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):ℂ:=
  (1/(step.L:ℂ))^2+∑i:Fin 4,histQ (-p) i*histQ p i

theorem actualOrdinaryComplexSiteGMesh432 (step:ActualOrdinaryHistoryStep)
    (m:LiftVector)(c:ℤ)(u:Fin 3→ℂ)(e:ActualJointGaugeSite432 N):
    let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
    actualOrdinaryComplexSiteG432 step
      (fun j=>actualPhysicalCenteredMeshWave432 N m c j.1*u j.2) e=
      actualPhysicalCenteredMeshWave432 N m c e.1*
        (actualOrdinaryGaugeSiteSymbol432 step p*u e.2):=by
  dsimp [actualOrdinaryComplexSiteG432]
  let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
  have hR:actualOrdinaryComplexRfine432
      (fun j=>actualPhysicalCenteredMeshWave432 N m c j.1*u j.2)=
      fun j=>actualPhysicalCenteredMeshWave432 N m c j.1.1*(-histQ p j.1.2*u j.2):=by
    funext j
    exact actualOrdinaryComplexRfineMesh432 m c u j
  rw [hR,actualOrdinaryComplexRfineTransposeMesh432]
  unfold actualOrdinaryGaugeSiteSymbol432
  simp_rw [←mul_assoc,neg_mul_neg]
  rw [←Finset.sum_mul]
  ring

theorem actualOrdinaryRfineMatrixRead432 (u:ActualJointGaugeSite432 N→ℝ)
    (e:ActualJointFineLink432 N):
    ((actualOrdinaryJointRFineMatrix432 N) *ᵥ u) e=
      actualOrdinaryJointRfine432 u e:=by
  classical
  simp [Matrix.mulVec,dotProduct,actualOrdinaryJointRFineMatrix432,
    actualOrdinaryJointRfine432,actualJointPhysicalUnit432,
    sub_mul,Finset.sum_sub_distrib]

theorem actualOrdinaryComplexSiteGReal432 (step:ActualOrdinaryHistoryStep)
    (u:ActualJointGaugeSite432 N→ℝ)(e:ActualJointGaugeSite432 N):
    actualOrdinaryComplexSiteG432 step (fun j=>(u j:ℂ)) e=
      ((actualOrdinaryJointSiteG432 (N:=N) step *ᵥ u) e:ℂ):=by
  have hR:actualOrdinaryComplexRfine432 (fun j=>(u j:ℂ))=
      fun j=>((actualOrdinaryJointRFineMatrix432 N *ᵥ u) j:ℂ):=by
    funext j
    rw [actualOrdinaryRfineMatrixRead432,actualOrdinaryComplexRfineReal432]
  unfold actualOrdinaryComplexSiteG432 actualOrdinaryJointSiteG432
  rw [hR,actualOrdinaryRfineTransposeComplexRead432]
  simp [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryComplexRfineMesh432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryComplexRfineTransposeMesh432

#print axioms Step17Source.Occupied.Marked.actualOrdinaryRfineTransposeEntry432

#print axioms Step17Source.Occupied.Marked.actualOrdinaryComplexSiteGMesh432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryComplexSiteGReal432
