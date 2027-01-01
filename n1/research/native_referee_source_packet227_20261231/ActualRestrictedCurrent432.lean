import ActualQReferenceLift432
import ActualUniformColumnChain432

/-! Actual two-current plane as restriction of the minimal odd
reading columns. Original Supercurrent Theorem3 chooses unit
reading u at level zero. The q-dependent coefficient is obtained
by exact inverse propagation, not by independent fits. -/
noncomputable section
open scoped BigOperators
namespace ChargeCalibration
open LatticeGap Filter Topology

/-- Embed the two physical current directions into the canonical
24-dimensional minimal odd block, then apply its fixed literal
reading isomorphism. Same pair of directions for every μ,α. -/
def currentEmbed (E : (LowOddIndex→ℂ) ≃ₗ[ℂ] (LowOddIndex→ℂ))
    (μ α : Fin 4) : Plane →ₗ[ℂ] (LowOddIndex→ℂ) where
  toFun := fun z => E (fun p => z 0 * oddCoord .S μ α p + z 1 * oddCoord .T μ α p)
  map_add' := by
    intro x y
    rw [← map_add]
    congr 1
    funext p
    simp only [Pi.add_apply]
    change (x 0+y 0)*oddCoord .S μ α p + (x 1+y 1)*oddCoord .T μ α p =
      (x 0*oddCoord .S μ α p+x 1*oddCoord .T μ α p) +
      (y 0*oddCoord .S μ α p+y 1*oddCoord .T μ α p)
    ring
  map_smul' := by
    intro c x
    rw [← map_smul]
    congr 1
    funext p
    change (c*x 0)*oddCoord .S μ α p + (c*x 1)*oddCoord .T μ α p =
      c*(x 0*oddCoord .S μ α p+x 1*oddCoord .T μ α p)
    ring

/-- Original dimensionless restricted step B = L^(7/2) M. All
histories carry the same physical L and reference spacing a0. -/
structure ActualRestrictedCurrent (History : Type*) (L a0 : ℝ) where
  full : History → ActualMinColumns
  B : History → ℕ → Plane ≃L[ℂ] Plane
  u : History → Plane
  unit : ∀ H, ‖u H‖=1
  mesh spin curvature : History → ℕ → ℝ
  mesh_zero : ∀ H, mesh H 0=a0
  mesh_pos : ∀ H q, 0<mesh H q
  spin_pos : ∀ H q, 0<spin H q
  curvature_pos : ∀ H q, 0<curvature H q
  spacing : ∀ H q, mesh H q=L*mesh H (q+1)
  intertwine : ∀ H q μ α (z : Plane),
    (full H).inverse7 q (currentEmbed (full H).E7 μ α z) =
      ((L^(7/2:ℝ):ℝ):ℂ) • currentEmbed (full H).E7 μ α ((B H q).symm z)
  fixed_step_bound : ∀ q, ∃ C ≥ 1, ∀ H,
    ‖(B H q).toContinuousLinearMap‖^2≤C
  late_uniform : ∀ ε>0, ∃ J, ∀ H q, J≤q →
    ‖(B H q).toContinuousLinearMap-ContinuousLinearMap.id ℂ Plane‖≤ε
  spin_uniform : ∀ ν>0, ∃ C>0, ∀ H q,
    (curvature H q)^2*(spin H q)^2 ≤ C*(L^ν)^q

/-- Exact integration backwards: u_{q+1}=L^-1/2 B_q^-1 u_q. -/
def ActualRestrictedCurrent.coeff {History : Type*} {L a0 : ℝ}
    (A : ActualRestrictedCurrent History L a0) (H : History) : ℕ → Plane
  | 0 => A.u H
  | q+1 => (((Real.sqrt L:ℝ):ℂ)⁻¹) • (A.B H q).symm (A.coeff H q)

theorem ActualRestrictedCurrent.coeff_nonzero {History : Type*} {L a0 : ℝ}
    (A : ActualRestrictedCurrent History L a0) (hL : 0<L) (H : History) (q : ℕ) :
    A.coeff H q ≠ 0 := by
  induction q with
  | zero =>
    intro hz
    have hu := A.unit H
    change A.u H = 0 at hz
    rw [hz,norm_zero] at hu
    norm_num at hu
  | succ q ih =>
    change (((Real.sqrt L:ℝ):ℂ)⁻¹) • (A.B H q).symm (A.coeff H q) ≠ 0
    apply smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hL).ne'))
    intro h
    apply ih
    apply (A.B H q).symm.injective
    simpa using h

theorem ActualRestrictedCurrent.coeff_transport {History : Type*} {L a0 : ℝ}
    (A : ActualRestrictedCurrent History L a0) (hL : 0<L) (H : History) (q : ℕ) :
    A.coeff H q = Real.sqrt L • (A.B H q) (A.coeff H (q+1)) := by
  rw [ActualRestrictedCurrent.coeff,map_smul,ContinuousLinearEquiv.apply_symm_apply,
    RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hL).ne'),one_smul]

/-- Thus the actual source produces the uniform chain data; the
initial cost is literally 1/a0 from the original unit reading. -/
def ActualRestrictedCurrent.toChainSource {History : Type*} {L a0 : ℝ}
    (A : ActualRestrictedCurrent History L a0) (hL : 0<L) (ha0 : 0<a0) :
    ActualCurrentChain History L where
  coeff := A.coeff
  mesh := A.mesh
  spin := A.spin
  curvature := A.curvature
  step H q := (A.B H q).toContinuousLinearMap
  nonzero := A.coeff_nonzero hL
  mesh_pos := A.mesh_pos
  spin_pos := A.spin_pos
  curvature_pos := A.curvature_pos
  spacing := A.spacing
  transport := A.coeff_transport hL
  initial := by
    refine ⟨1/a0,by positivity,fun H => ?_⟩
    rw [ActualRestrictedCurrent.coeff,A.unit,A.mesh_zero,one_pow]
  fixed_step_bound := A.fixed_step_bound
  late_uniform := A.late_uniform
  spin_uniform := A.spin_uniform

private theorem current_step_scale {L : ℝ} (hL : 0<L) :
    ((1/L:ℝ):ℂ)^4 * ((L^(7/2:ℝ):ℝ):ℂ) = (((Real.sqrt L:ℝ):ℂ))⁻¹ := by
  have hr : (1/L)^4 * L^(7/2:ℝ) = (Real.sqrt L)⁻¹ := by
    calc
      _ = L^(7/2:ℝ)/L^4 := by field_simp [hL.ne'] <;> ring
      _ = L^(7/2:ℝ)/L^(4:ℝ) := by rw [Real.rpow_natCast]
      _ = L^((7/2:ℝ)-4) := by rw [Real.rpow_sub hL]
      _ = L^(-(1/2:ℝ)) := by congr 1 <;> norm_num
      _ = _ := by rw [Real.rpow_neg hL.le,Real.sqrt_eq_rpow]
  exact_mod_cast hr

/-- The actual full 24-row inverse lift and the two-current
coefficient recursion produce exactly the same level-q reading,
for each μ,α. No separate fitted row or phase is admitted. -/
theorem ActualRestrictedCurrent.qReading_current {History : Type*} {L a0 : ℝ}
    (A : ActualRestrictedCurrent History L a0) (hL : 0<L)
    (H : History) (q : ℕ) (μ α : Fin 4) :
    qReading (fun s => ((A.full H).inverse7 s).toLinearMap) 0 q
      (A.mesh H q) (A.mesh H 0)
      (currentEmbed (A.full H).E7 μ α (A.u H)) =
    currentEmbed (A.full H).E7 μ α (A.coeff H q) := by
  induction q with
  | zero =>
    simp [qReading,orderedInverse,ActualRestrictedCurrent.coeff,
      div_self (A.mesh_pos H 0).ne']
  | succ q ih =>
    change qReading _ 0 (q+1) (A.mesh H (q+1)) (A.mesh H 0) _ = _
    rw [qReading_comp _ 0 q 1 _ (A.mesh H q) _ (A.mesh_pos H q) (A.mesh_pos H 0),ih]
    simp only [zero_add,qReading,orderedInverse,LinearMap.comp_apply,LinearMap.id_apply]
    rw [show A.mesh H (q+1)/A.mesh H q = 1/L by
      rw [A.spacing H q]; field_simp [(A.mesh_pos H (q+1)).ne',hL.ne'] <;> ring]
    rw [A.intertwine H q μ α,smul_smul,current_step_scale hL]
    rw [ActualRestrictedCurrent.coeff,map_smul]

end ChargeCalibration

#print axioms ChargeCalibration.ActualRestrictedCurrent.coeff_nonzero
#print axioms ChargeCalibration.ActualRestrictedCurrent.coeff_transport
#print axioms ChargeCalibration.ActualRestrictedCurrent.qReading_current
