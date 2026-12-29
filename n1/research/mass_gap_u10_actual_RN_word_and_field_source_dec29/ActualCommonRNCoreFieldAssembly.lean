import XuGap.ActualCommonRNFieldAssembly
import XuGap.FieldClosure
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R:UnitResolution H)
  (C D:ℕ→H→L[ℂ]H)
  (m m':ℕ) (K K':ℝ) (hK:0≤K) (hK':0≤K')
  (hC:∀ j,‖C j‖≤K*(1+(j:ℝ))^m) (hD:∀ j,‖D j‖≤K'*(1+(j:ℝ))^m')
  (M M':ℕ→ℕ) (L L':ℕ→ℝ) (hL:∀ r,0≤L r) (hL':∀ r,0≤L' r)
  (hB:∀ r j k:ℕ,(1+(k:ℝ))^r*‖R.band k*C j‖≤L r*(1+(j:ℝ))^(M r))
  (hB':∀ r j k:ℕ,(1+(k:ℝ))^r*‖R.band k*D j‖≤L' r*(1+(j:ℝ))^(M' r))
  (hPair:∀ j k (v u:H),⟪C j (R.band j v),R.band k u⟫_ℂ=⟪R.band j v,D k (R.band k u)⟫_ℂ)

include hK hC hK' hD hPair in
/-- Formal adjoints are inherited from the actual finite energy-band
pair relation, with FULL output columns, using both literal limits. -/
theorem actualRNFieldTotal_formal (v u:R.smooth):
    ⟪actualRNFieldTotal R C v,(u:H)⟫_ℂ=⟪(v:H),actualRNFieldTotal R D u⟫_ℂ:=by
  have hf:∀ n:ℕ, ⟪∑ j ∈ range n,C j (R.band j v),∑ k ∈ range n,R.band k u⟫_ℂ=
      ⟪∑ j ∈ range n,R.band j v,∑ k ∈ range n,D k (R.band k u)⟫_ℂ:=by
    intro n
    simp only [sum_inner,inner_sum,hPair]
  have hCv: Tendsto (fun n:ℕ=>∑ j∈range n,C j (R.band j v)) atTop (𝓝 (actualRNFieldTotal R C v)):=
    (actualRNFieldColumn_summable R C m K hK hC v).hasSum.tendsto_sum_nat
  have hDu: Tendsto (fun n:ℕ=>∑ k∈range n,D k (R.band k u)) atTop (𝓝 (actualRNFieldTotal R D u)):=
    (actualRNFieldColumn_summable R D m' K' hK' hD u).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique (hCv.inner (R.exhaustive u)) ((R.exhaustive v).inner hDu |>.congr' (Eventually.of_forall fun n=>(hf n).symm))

/-- Literal actual field and dagger columns assemble into a `CoreField`
on exactly the same (not merely a compatible) rapid energy submodule. -/
def actualRNCoreField : CoreField R.smooth where
  act:=actualRNFieldAct R C m K hK hC M L hL hB
  back:=actualRNFieldAct R D m' K' hK' hD M' L' hL' hB'
  formal v u:=actualRNFieldTotal_formal R C D m m' K K' hK hK' hC hD hPair v u

#print axioms XuGap.actualRNFieldTotal_formal
#print axioms XuGap.actualRNCoreField
end XuGap
