import ActualSelectedCurrent432
import Mathlib.Tactic

/-! Original Current phase §5: the actual fitted two-current
matrices are REAL in the S,T multiplicity coordinates. Reflection
therefore conjugates the transported coefficients, and both physical
current words at q are exactly their level-zero bare rows. -/
namespace ChargeCalibration
open LatticeGap GoT Filter Topology
open scoped BigOperators ComplexConjugate
noncomputable section

def conjugatePlane (z : Plane) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun r => conj (z r))

theorem conjugatePlane_apply (z : Plane) (r : Fin 2) :
    conjugatePlane z r = conj (z r) := rfl

theorem conjugatePlane_norm (z : Plane) : ‖conjugatePlane z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp [conjugatePlane_apply]

theorem conjugatePlane_real_smul (u : ℝ) (z : Plane) :
    conjugatePlane ((u:ℂ) • z) = (u:ℂ) • conjugatePlane z := by
  ext r
  simp [conjugatePlane_apply,PiLp.smul_apply,smul_eq_mul]

/-- Actual fitted inverse matrix commutes with conjugation on the
multiplicity plane. Original Phase §5 proves it from the antiunitary
particle/hole lift and real wave/gauge/ordered contractions. -/
def RealCurrentSteps {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) : Prop :=
  ∀ j q z, (A.B j q).symm (conjugatePlane z) =
    conjugatePlane ((A.B j q).symm z)

/-- Opposite current uses the conjugate physical reference vector
and the very same finite inverse matrices. -/
def reflectedRestricted {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) :
    ActualRestrictedCurrent ℕ L a0 where
  full := A.full
  B := A.B
  u := fun j => conjugatePlane (A.u j)
  unit := fun j => (conjugatePlane_norm _).trans (A.unit j)
  mesh := A.mesh
  spin := A.spin
  curvature := A.curvature
  mesh_zero := A.mesh_zero
  mesh_pos := A.mesh_pos
  spin_pos := A.spin_pos
  curvature_pos := A.curvature_pos
  spacing := A.spacing
  intertwine := A.intertwine
  fixed_step_bound := A.fixed_step_bound
  late_uniform := A.late_uniform
  spin_uniform := A.spin_uniform

theorem reflectedRestricted_coeff {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0)
    (H : RealCurrentSteps A) (j q : ℕ) :
    (reflectedRestricted A).coeff j q = conjugatePlane (A.coeff j q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [ActualRestrictedCurrent.coeff,reflectedRestricted,ih,H j q]
    rw [← Complex.ofReal_inv,conjugatePlane_real_smul]

/-- Raw smears are linear both in the physical polynomial and in
the profile. This is pointwise finite lattice algebra, before
taking expectation or limits. -/
theorem rawSmear_add_raw (tr : Trajectory) (i N : ℕ) (P Q : Raw) (f : Test) :
    rawSmear tr i N (P+Q) f=rawSmear tr i N P f+rawSmear tr i N Q f := by
  funext U
  simp [rawSmear,map_add,smul_add,Finset.sum_add_distrib]

theorem rawSmear_smul_raw (tr : Trajectory) (i N : ℕ) (P : Raw) (f : Test) (z : ℂ) :
    rawSmear tr i N (z•P) f=z•rawSmear tr i N P f := by
  funext U
  simp only [rawSmear,Pi.smul_apply,map_smul,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ring

theorem rawSmear_smul_profile (tr : Trajectory) (i N : ℕ) (P : Raw) (f : Test) (z : ℂ) :
    rawSmear tr i N P (z•f)=z•rawSmear tr i N P f := by
  funext U
  simp only [rawSmear,Pi.smul_apply,SchwartzMap.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ring

theorem qRefCurrentField_raw (tr : Trajectory) (i N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (profiles : CalibrationProfile→Test) (k : CurrentKind)
    (μ α : Fin 4) (p : CalibrationProfile) :
    qRefSlotField tr i N q C t h profiles ⟨.current k μ α,p⟩ =
      rawSmear tr i N (qRefTag C q (N-q) (tr.a N) (tr.a q) t h (.current k μ α)) (profiles p) := by
  funext U
  unfold qRefSlotField
  rw [qRefCurrent_mean_zero]
  simp [qRefSlotSmear]

/-- Original level-zero physical current (not a separately
normalized q-dependent current). -/
def physicalCurrentSmear (tr : Trajectory) (i N : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (u : Plane) (μ α : Fin 4) (f : Test) : Config (tr.size i N) → Obs (tr.size i N) :=
  rawSmear tr i N (qRefRaw oldOddBasis C.E7 (fun s => (C.inverse7 s).toLinearMap)
    0 N (tr.a N) (tr.a 0) t h 1 1 (currentEmbed C.E7 μ α u)) f

/-- Exact finite physical current read at level zero equals the
actual q-reference combination on ANY test, as soon as N≥q. -/
theorem physicalCurrent_eq_qCombination {tr : Trajectory} {i N q : ℕ}
    {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) (hL : 0<L)
    (j : ℕ) (hmesh : ∀ s, A.mesh j s=tr.a s) (hN : q≤N)
    (t h : ℝ) (μ α : Fin 4) (profiles : CalibrationProfile→Test) (p : CalibrationProfile) :
    physicalCurrentSmear tr i N (A.full j) t h (A.u j) μ α (profiles p) =
      A.coeff j q 0 • qRefSlotField tr i N q (A.full j) t h profiles ⟨.current .S μ α,p⟩ +
      A.coeff j q 1 • qRefSlotField tr i N q (A.full j) t h profiles ⟨.current .T μ α,p⟩ := by
  have hr := actual_current_same_raw A hL j q (N-q) μ α t h
  rw [Nat.add_sub_of_le hN] at hr
  simp only [hmesh] at hr
  unfold physicalCurrentSmear
  rw [← hr,qRefPhysical_raw_expand,rawSmear_add_raw,rawSmear_smul_raw,rawSmear_smul_raw,
    qRefCurrentField_raw,qRefCurrentField_raw]

/-- The actual opposite current uses conjugate coefficients in the
literal first slot. No independent q-dependent phase is fitted. -/
theorem reflectedCurrent_eq_qCombination {tr : Trajectory} {i N q : ℕ}
    {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) (hL : 0<L)
    (H : RealCurrentSteps A) (j : ℕ) (hmesh : ∀ s,A.mesh j s=tr.a s) (hN : q≤N)
    (t h : ℝ) (μ α : Fin 4) (profiles : CalibrationProfile→Test) (p : CalibrationProfile) :
    physicalCurrentSmear tr i N (A.full j) t h (conjugatePlane (A.u j)) μ α (profiles p) =
      conj (A.coeff j q 0) • qRefSlotField tr i N q (A.full j) t h profiles ⟨.current .S μ α,p⟩ +
      conj (A.coeff j q 1) • qRefSlotField tr i N q (A.full j) t h profiles ⟨.current .T μ α,p⟩ := by
  have he := physicalCurrent_eq_qCombination (reflectedRestricted A) hL j hmesh hN
    t h μ α profiles p
  simpa [reflectedRestricted_coeff A H,reflectedRestricted,conjugatePlane_apply] using he

end
end ChargeCalibration

#print axioms ChargeCalibration.reflectedRestricted_coeff
#print axioms ChargeCalibration.physicalCurrent_eq_qCombination
#print axioms ChargeCalibration.reflectedCurrent_eq_qCombination

namespace ChargeCalibration
open scoped BigOperators ComplexConjugate
noncomputable section

/-- Original Phase §5 gives entrywise reality of the forward M_s
(and hence B_s=L^{7/2}M_s). Inversion preserves this exact
antilinear intertwining, without fitting a second phase. -/
theorem realCurrentSteps_of_real_forward {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0)
    (H : ∀ j q r t, conj (planeMatrix (A.B j q).toContinuousLinearMap r t) =
      planeMatrix (A.B j q).toContinuousLinearMap r t) :
    RealCurrentSteps A := by
  have hf (j q : ℕ) (z : Plane) :
      A.B j q (conjugatePlane z)=conjugatePlane (A.B j q z) := by
    ext r
    calc
      _ = planeMap (planeMatrix (A.B j q).toContinuousLinearMap) (conjugatePlane z) r := by
        rw [planeMap_matrix]
      _ = conj (planeMap (planeMatrix (A.B j q).toContinuousLinearMap) z r) := by
        simp only [planeMap_apply,conjugatePlane_apply,map_sum,map_mul,H]
      _ = _ := by rw [planeMap_matrix,conjugatePlane_apply]
  intro j q z
  apply (A.B j q).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,hf,ContinuousLinearEquiv.apply_symm_apply]

end
end ChargeCalibration

#print axioms ChargeCalibration.realCurrentSteps_of_real_forward
