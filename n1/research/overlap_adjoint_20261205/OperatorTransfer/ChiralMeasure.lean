import ChiralSpectral
import LocalBounds.PhysicalPVM

/-!
# Polarized joint spectral measure of two chiral fields

Away from the origin the two signs give the same diagonal measure,
also after a relative phase. Subtract the value of the multiplier at
zero before using that equality. This treats a possible vacuum atom
exactly.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose
open scoped InnerProduct
variable {g : Generators m} {φ : Grading s} (q : Charges g φ)
    {x y : D} {a b : H} {A B : Ops D}

open Spectral
open scoped ENNReal
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
variable (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))


include unit mul strong motion in
theorem equal_off_origin (hx : x ∈ chiralCore q) (hy : ∀ i, q.physical.Q i y = 0)
    (z : ℂ) :
    (physicalMeasure m ((y:H)+z • (x:H))).restrict {(0:Four)}ᶜ =
    (physicalMeasure m ((y:H)-z • (x:H))).restrict {(0:Four)}ᶜ := by
  classical
  obtain ⟨_,mass,_,self,idm,_⟩ := physical_pvm g q.positive
  ext K hk
  rw [Measure.restrict_apply hk,Measure.restrict_apply hk]
  let L : Set Four := K ∩ {(0:Four)}ᶜ
  have hl : MeasurableSet L := hk.inter (measurableSet_singleton _).compl
  have hz : 0 ∉ L := fun h => h.2 rfl
  let R := physicalProj m L
  have hs : ContinuousLinearMap.adjoint R = R := (self L hl).1
  have hi : R * R = R := (idm L L hl hl).trans (by rw [inter_self])
  have ho : ⟪R y,z • R x⟫_ℂ = 0 := by
    rw [inner_smul_right,← ContinuousLinearMap.adjoint_inner_right,hs,
      ← ContinuousLinearMap.mul_apply,hi]
    rw [show ⟪(y:H),R x⟫_ℂ = 0 from (chiral_projection q T unit mul strong motion hx hy hl).trans
      (if_neg hz),mul_zero]
  rw [mass _ _ hl,mass _ _ hl,map_add,map_sub,map_smul]
  have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  have neg : ⟪R y,-(z • R x)⟫_ℂ = 0 := by rw [inner_neg_right,ho,neg_zero]
  have hm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ neg
  rw [norm_neg,← sub_eq_add_neg] at hm
  simp only [pow_two]
  exact congrArg ENNReal.ofReal (hn.trans hm.symm)

omit [CompleteSpace H] in
theorem difference_integral {μ ν : Measure Four} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ.restrict {(0:Four)}ᶜ = ν.restrict {(0:Four)}ᶜ)
    {f : Four → ℂ} (hm : Integrable f μ) (hn : Integrable f ν) :
    (∫ p, f p ∂μ) - (∫ p, f p ∂ν) =
      f 0 * ((μ.real univ : ℂ) - (ν.real univ : ℂ)) := by
  have aux (p : Four) (hp : p ∉ ({(0:Four)} : Set Four)ᶜ) : f p - f 0 = 0 := by
    simp only [mem_compl_iff,mem_singleton_iff,not_not] at hp
    rw [hp,sub_self]
  have he : (∫ p, f p - f 0 ∂μ) = ∫ p, f p - f 0 ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero aux (μ := μ),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero aux (μ := ν),h]
  rw [integral_sub hm (integrable_const _),integral_sub hn (integrable_const _),
    integral_const,integral_const,Complex.real_smul,Complex.real_smul] at he
  linear_combination he

include q unit mul strong motion in
theorem chiral_difference (hx : x ∈ chiralCore q) (hy : ∀ i, q.physical.Q i y = 0)
    (z : ℂ) {f : Four → ℂ} (hf : ∀ v, Integrable f (physicalMeasure m v)) :
    (∫ p, f p ∂physicalMeasure m ((y:H)+z • (x:H))) -
    (∫ p, f p ∂physicalMeasure m ((y:H)-z • (x:H))) =
      f 0 * (⟪(y:H)+z • (x:H),(y:H)+z • (x:H)⟫_ℂ -
        ⟪(y:H)-z • (x:H),(y:H)-z • (x:H)⟫_ℂ) := by
  obtain ⟨law,mass,one,_⟩ := physical_pvm g q.positive
  haveI fin (v) : IsFiniteMeasure (physicalMeasure m v) := (law v).1
  have total (v) : ((physicalMeasure m v).real univ : ℂ) = ⟪v,v⟫_ℂ := by
    rw [Measure.real,mass v univ MeasurableSet.univ,one,ContinuousLinearMap.one_apply,
      ENNReal.toReal_ofReal (sq_nonneg _),inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  rw [difference_integral (equal_off_origin q T unit mul strong motion hx hy z) (hf _) (hf _),
    total,total]

#print axioms XuGap.EnergyUnits.equal_off_origin
#print axioms XuGap.EnergyUnits.difference_integral
#print axioms XuGap.EnergyUnits.chiral_difference
end EnergyUnits
end XuGap
