import D4Bridge.CurrentDomain

/-! Evaluate the two sides of the adjoint relation separately. Real smears of the trace correction preserve the relation. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] (F : PointMultiplet S V τ)

def braValue (f : τ) (t : Bool) (u v : D) : V →ₛₗ[starRingEnd ℂ] ℂ where
  toFun a := ⟪F.smear f t a u,v⟫_ℂ
  map_add' a b := by rw [map_add,LinearMap.add_apply,inner_add_left]
  map_smul' c a := by rw [map_smul,LinearMap.smul_apply,inner_smul_left]; rfl

def ketValue (f : τ) (t : Bool) (u v : D) : V →ₗ[ℂ] ℂ where
  toFun a := ⟪u,F.smear f t a v⟫_ℂ
  map_add' a b := by rw [map_add,LinearMap.add_apply,inner_add_right]
  map_smul' c a := by rw [map_smul,LinearMap.smul_apply,inner_smul_right]; rfl

variable (f : τ) (t : Bool) (u v : D)

theorem bra_mixed (x y : SpinSlot) :
    braValue F f t u v (currentPair F x y) =
      -ketValue F f t u v (currentPair F x.swap y.swap) := by
  rw [← map_neg]
  exact paired_mixed F x y f t u v

theorem bra_stress (κ : ℝ) (x y : SpinSlot) :
    braValue F f t u v (currentStress F κ x y) =
    ketValue F f t u v (currentStress F κ x.swap y.swap) := by
  simp only [currentStress,map_smul,map_smulₛₗ,map_add,bra_mixed,map_inv₀,map_mul,
    map_ofNat,Complex.conj_I,Complex.conj_ofReal,mul_neg,neg_mul,inv_neg,
    ← neg_add,neg_smul,smul_neg,neg_neg,RingHom.id_apply]

theorem bra_trace (κ : ℝ) :
    braValue F f t u v (traceCorrection (currentStress F κ)) =
    ketValue F f t u v (traceCorrection (currentStress F κ)) := by
  simp only [traceCorrection,map_neg,map_add,map_sub,bra_stress,Prod.swap_prod_mk]
  abel

theorem paired_stress (κ : ℝ) (x y : SpinSlot) :
    pairedAt F (fzStress F κ x y) (fzStress F κ x.swap y.swap) := by
  intro a b i j
  change braValue F a b i j _ = ketValue F a b i j _
  have hm : spinMetric x.swap y.swap = spinMetric x y := mul_comm _ _
  rw [fzStress,map_add,bra_stress,map_smulₛₗ,bra_trace,spinMetric_map,fzStress,hm,
    map_add,map_smul]

#print axioms XuGap.NativeSchwartz.braValue
#print axioms XuGap.NativeSchwartz.ketValue
#print axioms XuGap.NativeSchwartz.bra_mixed
#print axioms XuGap.NativeSchwartz.bra_stress
#print axioms XuGap.NativeSchwartz.bra_trace
#print axioms XuGap.NativeSchwartz.paired_stress
end XuGap.NativeSchwartz
