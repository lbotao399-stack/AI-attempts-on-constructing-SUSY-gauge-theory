import Step08ActualAPSpatialReflection
import Step08ActualSpinReflectionOrientation
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.LinearAlgebra.Matrix.Reindex
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

def reflectComponentPerm (cut : Lattice N) (μ : Fin 4) : Equiv.Perm (Component N) :=
  { toFun := reflectComponent cut μ
    invFun := reflectComponent cut μ
    left_inv := reflectComponent_involutive cut μ
    right_inv := reflectComponent_involutive cut μ }

def reflectSitePull (cut : Lattice N) (μ : Fin 4) : FieldOp N ≃⋆ₐ[ℝ] FieldOp N where
  toRingEquiv := (Matrix.reindexAlgEquiv ℝ ℂ (reflectComponentPerm cut μ)).toRingEquiv
  map_smul' r A := map_smul (Matrix.reindexAlgEquiv ℝ ℂ (reflectComponentPerm cut μ)) r A
  map_star' A := by
    ext p q
    rfl

theorem reflectSitePull_apply (cut : Lattice N) (μ : Fin 4) (A : FieldOp N) (p q : Component N) :
    reflectSitePull cut μ A p q=A (reflectComponent cut μ p) (reflectComponent cut μ q) := rfl

theorem reflectSitePull_spin (cut : Lattice N) (μ : Fin 4) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    reflectSitePull cut μ (onSpin A)=onSpin A := by
  ext p q
  rw [reflectSitePull_apply]
  have he : reflectSite cut μ p.1=reflectSite cut μ q.1 ↔ p.1=q.1 :=
    (reflectSite_involutive cut μ).injective.eq_iff
  simp [reflectComponent,onSpin,he]

theorem reflectSitePull_hop (cut : Lattice N) (μ i : Fin 4) (U : GaugeField N) :
    reflectSitePull cut μ (hopping cut U i)=
      if i=μ then star (hopping cut (reflectGauge cut μ U) i)
      else hopping cut (reflectGauge cut μ U) i := by
  by_cases h : i=μ
  · subst i
    rw [if_pos rfl, ← star_star (hopping cut U μ),map_star]
    congr 1
    ext p q
    rw [reflectSitePull_apply]
    exact (actual_ap_reflected_hop_reverse cut μ U p q).symm
  · rw [if_neg h]
    ext p q
    rw [reflectSitePull_apply]
    exact (actual_ap_reflected_hop_forward cut μ i h U p q).symm

def reflectionSpin (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := I • (gammaFive*gamma μ)

theorem reflectionSpin_star (μ : Fin 4) : star (reflectionSpin μ)=reflectionSpin μ := by
  unfold reflectionSpin
  change star (I • (YM.CF.grading*YM.CF.gammaOp μ))= I • (YM.CF.grading*YM.CF.gammaOp μ)
  rw [star_smul,star_mul,(YM.CF.gammaAdj μ).star_eq,YM.CF.gradingAdj.star_eq,
    show star I = -I from Complex.conj_I]
  rw [show YM.CF.gammaOp μ * YM.CF.grading = -(YM.CF.grading * YM.CF.gammaOp μ) from by rw [YM.CF.gradingSwap μ,neg_neg]]
  rw [smul_neg,neg_smul,neg_neg]

theorem onSpin_star_reflect (A : Matrix (Fin 4) (Fin 4) ℂ) :
    star (onSpin (N:=N) A)=onSpin (star A) := by
  rw [← spin_is,YM.CF.Lat.spin_adj,spin_is]

def actualReflectionUnitary (N : ℕ+) (μ : Fin 4) : unitary (FieldOp N) :=
  ⟨onSpin (reflectionSpin μ), by
    have h : reflectionSpin μ*reflectionSpin μ=1 := (actual_author_reflection_quarter_binding μ).1
    rw [mem_unitaryGroup_iff,onSpin_star_reflect,reflectionSpin_star,spin_mul,h,spin_one]⟩

def actualLinearReflection (cut : Lattice N) (μ : Fin 4) : FieldOp N ≃⋆ₐ[ℝ] FieldOp N :=
  (reflectSitePull cut μ).trans (Unitary.conjStarAlgAut ℝ (FieldOp N) (actualReflectionUnitary N μ))

theorem actualLinearReflection_apply (cut : Lattice N) (μ : Fin 4) (A : FieldOp N) :
    actualLinearReflection cut μ A =
      onSpin (reflectionSpin μ)*reflectSitePull cut μ A*onSpin (reflectionSpin μ) := by
  change onSpin (reflectionSpin μ)*reflectSitePull cut μ A*star (onSpin (reflectionSpin μ))=_
  rw [onSpin_star_reflect,reflectionSpin_star]

theorem actualLinearReflection_gamma (cut : Lattice N) (μ i : Fin 4) :
    actualLinearReflection cut μ (onSpin (gamma i))= if μ=i then -onSpin (gamma i) else onSpin (gamma i) := by
  rw [actualLinearReflection_apply,reflectSitePull_spin,spin_mul,spin_mul]
  have h := actual_author_reflection_all_gamma μ i
  change reflectionSpin μ * gamma i * reflectionSpin μ = _ at h
  rw [h]
  split_ifs <;> simp [spin_neg]

theorem actualLinearReflection_grading (cut : Lattice N) (μ : Fin 4) :
    actualLinearReflection cut μ (onSpin gammaFive)= -onSpin gammaFive := by
  rw [actualLinearReflection_apply,reflectSitePull_spin,spin_mul,spin_mul]
  have h := (actual_author_reflection_quarter_binding μ).2.2.1
  change reflectionSpin μ * gammaFive * reflectionSpin μ= -gammaFive at h
  rw [h,spin_neg]

theorem spin_hop_star_comm (A : Matrix (Fin 4) (Fin 4) ℂ)
    (cut : Lattice N) (U : GaugeField N) (i : Fin 4) :
    onSpin A*star (hopping cut U i)=star (hopping cut U i)*onSpin A := by
  have h := congrArg Matrix.transpose (spin_hop cut U Aᵀ i)
  rw [transpose_mul,transpose_mul,spin_transpose,transpose_transpose,hop_transpose] at h
  exact h.symm

theorem actualLinearReflection_hop (cut : Lattice N) (μ i : Fin 4) (U : GaugeField N) :
    actualLinearReflection cut μ (hopping cut U i)=
      if i=μ then star (hopping cut (reflectGauge cut μ U) i)
      else hopping cut (reflectGauge cut μ U) i := by
  rw [actualLinearReflection_apply,reflectSitePull_hop]
  have hs : onSpin (N:=N) (reflectionSpin μ)*onSpin (reflectionSpin μ)=1 := by
    have h : reflectionSpin μ*reflectionSpin μ=1 := (actual_author_reflection_quarter_binding μ).1
    rw [spin_mul,h,spin_one]
  by_cases h : i=μ
  · rw [if_pos h,spin_hop_star_comm, mul_assoc,hs,mul_one]
  · rw [if_neg h,spin_hop,mul_assoc,hs,mul_one]

theorem actualWilson_reflection (cut : Lattice N) (μ : Fin 4) (U : GaugeField N) :
    actualLinearReflection cut μ (wilson cut U)=wilson cut (reflectGauge cut μ U) := by
  unfold wilson
  simp only [map_add,map_sub,map_neg,map_one,map_sum,map_smul,map_mul,map_star,
    actualLinearReflection_hop,actualLinearReflection_gamma]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i=μ
  · subst i
    rw [if_pos rfl,star_star,add_comm (star (hopping cut (reflectGauge cut μ U) μ)),
      show star (hopping cut (reflectGauge cut μ U) μ)-hopping cut (reflectGauge cut μ U) μ =
        -(hopping cut (reflectGauge cut μ U) μ-star (hopping cut (reflectGauge cut μ U) μ)) by abel,
      smul_neg,if_pos rfl,neg_mul_neg]
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem actualHermitianWilson_reflection (cut : Lattice N) (μ : Fin 4) (U : GaugeField N) :
    actualLinearReflection cut μ (hermitianWilson cut U)= -(hermitianWilson cut (reflectGauge cut μ U)) := by
  unfold hermitianWilson
  rw [map_mul,actualLinearReflection_grading,actualWilson_reflection,neg_mul]

#print axioms actualLinearReflection_gamma
#print axioms actualLinearReflection_grading
#print axioms actualLinearReflection_hop
#print axioms actualWilson_reflection
#print axioms actualHermitianWilson_reflection
end
end Paper
