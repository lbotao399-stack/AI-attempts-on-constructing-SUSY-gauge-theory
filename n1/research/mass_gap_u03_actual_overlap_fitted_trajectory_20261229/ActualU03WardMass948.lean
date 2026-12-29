import Mathlib

/-! Original AP separated Ward reading at actual fitted massless
trajectory: no uniform inverse determinant needed for exact zero.
One common real target avoids countably many finite zero sets. -/
noncomputable section
namespace XuGap.ActualU03WardMass948
open MeasureTheory Filter Set
open scoped BigOperators

def wardMass (c₁ c₂ s₁ s₂ τ₁ τ₂:ℝ):ℝ :=
  (s₂*τ₁-s₁*τ₂)/(c₁*τ₂-c₂*τ₁)

theorem mass_zero (c₁ c₂ s₁ s₂ τ₁ τ₂ a:ℝ)
    (hc:c₁=0) (hs:s₂=0) (ht:τ₂=0) (hc₂:c₂≠0) (ht₁:τ₁≠0) (_ha:a>0) :
    c₁*τ₂-c₂*τ₁≠0 ∧ a⁻¹*wardMass c₁ c₂ s₁ s₂ τ₁ τ₂=0 := by
  constructor
  · simp [hc,ht,hc₂,ht₁,mul_ne_zero]
  · simp [wardMass,hs,ht]
    -- no denominator bound beyond nonzero itself

theorem common_nonzero {T:Type*} [MeasurableSpace T] (μ:Measure T) [NoAtoms μ]
    (bad:ℕ→Set T) (hb:∀ n,(bad n).Countable) :
    ∀ᵐ t ∂μ,∀ n,t∉bad n := by
  have h : (⋃ n,bad n).Countable:=Set.countable_iUnion hb
  have hm:μ (⋃ n,bad n)=0:=h.measure_zero μ
  have he : ∀ᵐ t ∂μ,t∉⋃ n,bad n:=by
    rw [ae_iff]
    have hs:{t:T|¬t∉⋃ n,bad n}=⋃ n,bad n:=by ext t; simp
    rw [hs]
    exact hm
  filter_upwards [he] with t ht
  simpa using ht

end XuGap.ActualU03WardMass948
end
#print axioms XuGap.ActualU03WardMass948.mass_zero
#print axioms XuGap.ActualU03WardMass948.common_nonzero
