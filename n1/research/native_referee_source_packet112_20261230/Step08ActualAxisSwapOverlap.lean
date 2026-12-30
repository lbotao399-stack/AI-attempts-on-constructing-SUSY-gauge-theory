import Step08ActualAxisPermutationGeometry
import Step08ActualAxisSwapSpin
import Step08ActualOverlapReflection
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- Pull back site indices by the actual forward coordinate permutation. -/
def axisSitePull (e : Equiv.Perm (Fin 4)) : FieldOp N ≃⋆ₐ[ℝ] FieldOp N where
  toRingEquiv := (Matrix.reindexAlgEquiv ℝ ℂ (permuteComponent e).symm).toRingEquiv
  map_smul' r A := map_smul (Matrix.reindexAlgEquiv ℝ ℂ (permuteComponent e).symm) r A
  map_star' A := by ext p q; rfl

theorem axisSitePull_apply (e : Equiv.Perm (Fin 4)) (A : FieldOp N) (p q : Component N) :
    axisSitePull e A p q=A (permuteComponent e p) (permuteComponent e q) := rfl

theorem axisSitePull_spin (e : Equiv.Perm (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    axisSitePull e (onSpin (N:=N) A)=onSpin A := by
  ext p q
  rw [axisSitePull_apply]
  have he : permuteSite e p.1=permuteSite e q.1 ↔ p.1=q.1 := by
    change (permuteSiteEquiv (N:=N) e) p.1=(permuteSiteEquiv (N:=N) e) q.1 ↔ _
    exact (permuteSiteEquiv e).injective.eq_iff
  simp [permuteComponent,onSpin,permuteSiteEquiv,he,Prod.map]

theorem axisSitePull_hop (e : Equiv.Perm (Fin 4)) (cut : Lattice N) (U : GaugeField N) (k : Fin 4) :
    axisSitePull e (hopping (permuteSite e cut) U (e k)) = hopping cut (permuteGauge e U) k := by
  ext p q
  rw [axisSitePull_apply]
  exact (actual_ap_permuted_hop e cut U k p q).symm

def actualAxisSwapUnitary (N : ℕ+) (i j : Fin 4) (h : i≠j) : unitary (FieldOp N) :=
  ⟨onSpin (axisSwapSpin i j), by
    rw [mem_unitaryGroup_iff,onSpin_star_reflect,actual_axisSwapSpin_star,spin_mul,
      (actual_axisSwapSpin_binding i j h).1,spin_one]⟩

def actualLinearAxisSwap (i j : Fin 4) (h : i≠j) : FieldOp N ≃⋆ₐ[ℝ] FieldOp N :=
  (axisSitePull (Equiv.swap i j)).trans
    (Unitary.conjStarAlgAut ℝ (FieldOp N) (actualAxisSwapUnitary N i j h))

theorem actualLinearAxisSwap_apply (i j : Fin 4) (h : i≠j) (A : FieldOp N) :
    actualLinearAxisSwap i j h A =
      onSpin (axisSwapSpin i j)*axisSitePull (Equiv.swap i j) A*onSpin (axisSwapSpin i j) := by
  change onSpin (axisSwapSpin i j)*axisSitePull (Equiv.swap i j) A*star (onSpin (axisSwapSpin i j))=_
  rw [onSpin_star_reflect,actual_axisSwapSpin_star]

theorem actualLinearAxisSwap_gamma (i j k : Fin 4) (h : i≠j) :
    actualLinearAxisSwap i j h (onSpin (N:=N) (gamma k))=onSpin (gamma (Equiv.swap i j k)) := by
  rw [actualLinearAxisSwap_apply,axisSitePull_spin,spin_mul,spin_mul,actual_axisSwapSpin_gamma i j k h]

theorem actualLinearAxisSwap_grading (i j : Fin 4) (h : i≠j) :
    actualLinearAxisSwap i j h (onSpin (N:=N) gammaFive)= -onSpin gammaFive := by
  rw [actualLinearAxisSwap_apply,axisSitePull_spin,spin_mul,spin_mul,
    (actual_axisSwapSpin_binding i j h).2.2,spin_neg]

theorem actualLinearAxisSwap_hop (i j k : Fin 4) (h : i≠j) (d : ZMod N.val) (U : GaugeField N) :
    actualLinearAxisSwap i j h (hopping (fun _=>d) U k)=
      hopping (fun _=>d) (permuteGauge (Equiv.swap i j) U) (Equiv.swap i j k) := by
  rw [actualLinearAxisSwap_apply]
  have hs := axisSitePull_hop (Equiv.swap i j) (fun _=>d) U (Equiv.swap i j k)
  rw [Equiv.swap_apply_self,permuteSite_constantCut] at hs
  rw [hs,spin_hop,mul_assoc,spin_mul,(actual_axisSwapSpin_binding i j h).1,spin_one,mul_one]

theorem actualWilson_axisSwap (i j : Fin 4) (h : i≠j) (d : ZMod N.val) (U : GaugeField N) :
    actualLinearAxisSwap i j h (wilson (fun _=>d) U)=
      wilson (fun _=>d) (permuteGauge (Equiv.swap i j) U) := by
  unfold wilson
  simp only [map_add,map_sub,map_neg,map_one,map_sum,map_smul,map_mul,map_star,
    actualLinearAxisSwap_hop,actualLinearAxisSwap_gamma]
  congr 1
  apply Fintype.sum_equiv (Equiv.swap i j)
  intro k
  rfl

theorem actualHermitianWilson_axisSwap (i j : Fin 4) (h : i≠j) (d : ZMod N.val) (U : GaugeField N) :
    actualLinearAxisSwap i j h (hermitianWilson (fun _=>d) U)=
      -(hermitianWilson (fun _=>d) (permuteGauge (Equiv.swap i j) U)) := by
  unfold hermitianWilson
  rw [map_mul,actualLinearAxisSwap_grading,actualWilson_axisSwap,neg_mul]

/-- Actual finite overlap covariance for any distinct axis transposition,
with constant AP cut, before taking continuum limits. -/
theorem actualOverlap_axisSwap (i j : Fin 4) (h : i≠j) (d : ZMod N.val) (U : GaugeField N)
    (hU : Regular U) :
    actualLinearAxisSwap i j h (overlap (fun _=>d) U) =
      overlap (fun _=>d) (permuteGauge (Equiv.swap i j) U) := by
  let F := actualLinearAxisSwap (N:=N) i j h
  let A := hermitianWilson (fun _=>d) U
  let B := hermitianWilson (fun _=>d) (permuteGauge (Equiv.swap i j) U)
  have hA : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 (fun _=>d) U hU).1
  have hFa : IsSelfAdjoint (F A) := by rw [isSelfAdjoint_iff,←map_star,hA.star_eq]
  have hAB : F A= -B := actualHermitianWilson_axisSwap i j h d U
  have hB : IsSelfAdjoint B := by
    have hc := hFa
    rw [hAB,isSelfAdjoint_iff,star_neg,neg_inj] at hc
    exact hc
  have hcontinuous : Continuous F := F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hsign : F (cfc Real.sign A)=cfc Real.sign (F A) :=
    F.toStarAlgHom.map_cfc Real.sign A (A.finite_real_spectrum.continuousOn _) hcontinuous hA hFa
  change F ((1/2:ℝ) • (1+onSpin gammaFive*cfc Real.sign A)) =
    (1/2:ℝ) • (1+onSpin gammaFive*cfc Real.sign B)
  rw [map_smul,map_add,map_one,map_mul,show F (onSpin gammaFive)= -onSpin gammaFive from actualLinearAxisSwap_grading i j h,
    hsign,hAB,finite_hermitian_sign_neg B hB,neg_mul_neg]

#print axioms axisSitePull_spin
#print axioms axisSitePull_hop
#print axioms actualLinearAxisSwap_gamma
#print axioms actualLinearAxisSwap_hop
#print axioms actualWilson_axisSwap
#print axioms actualHermitianWilson_axisSwap
#print axioms actualOverlap_axisSwap
end
end Paper
