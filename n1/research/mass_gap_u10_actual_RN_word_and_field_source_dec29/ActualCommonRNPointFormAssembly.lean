import XuGap.ActualCommonRNPointAssemblySeries
import Mathlib.Order.Filter.AtTopBot.Prod
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H D:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup D] [Module ℂ D]
  (E:EnergyPieces D H) (m:ℕ) (C:ℝ) (hC:0≤C)
  (B:Momentum→ℕ→ℕ→H→L[ℂ]H)
  (hB:∀ x (j k:ℕ),‖B x j k‖≤ C*(1+(j:ℝ)+k)^m)
  (hCont:∀ j k (u v:H),Continuous fun x=>⟪u,B x j k v⟫_ℂ)

include hC hB in
def actualRNPointRead (x:Momentum):D→ₗ⋆[ℂ]D→ₗ[ℂ]ℂ where
  toFun u:={
    toFun v:=∑' q,actualPointAssemblyTerm E B x u v q
    map_add' v w:=by
      simp only [actualPointAssemblyTerm,map_add,inner_add_right]
      exact (actualPointAssemblyTerm_summable E m C hC B hB x u v).tsum_add
        (actualPointAssemblyTerm_summable E m C hC B hB x u w)
    map_smul' c v:=by
      change (∑' q,actualPointAssemblyTerm E B x u (c•v) q)=c•(∑' q,actualPointAssemblyTerm E B x u v q)
      simp only [actualPointAssemblyTerm,map_smul,inner_smul_right,smul_eq_mul]
      exact (actualPointAssemblyTerm_summable E m C hC B hB x u v).tsum_const_smul c }
  map_add' u w:=by
    ext v
    change (∑' q,actualPointAssemblyTerm E B x (u+w) v q)=(∑' q,actualPointAssemblyTerm E B x u v q)+(∑' q,actualPointAssemblyTerm E B x w v q)
    simp only [actualPointAssemblyTerm,map_add,inner_add_left]
    exact (actualPointAssemblyTerm_summable E m C hC B hB x u v).tsum_add
      (actualPointAssemblyTerm_summable E m C hC B hB x w v)
  map_smul' c u:=by
    ext v
    change (∑' q,actualPointAssemblyTerm E B x (c•u) v q)=conj c•(∑' q,actualPointAssemblyTerm E B x u v q)
    simp only [actualPointAssemblyTerm,map_smul,inner_smul_left,smul_eq_mul]
    exact (actualPointAssemblyTerm_summable E m C hC B hB x u v).tsum_const_smul (conj c)

include hC hB hCont in
/-- Actual point form reconstructed on the literal smooth-energy domain
from same bounded point-band rows at all positions. -/
def actualRNPointForm : PointForm E where
  read:=actualRNPointRead E m C hC B hB
  continuous u v:=by
    change Continuous fun x=>∑' q,actualPointAssemblyTerm E B x u v q
    exact continuous_tsum (fun q=>hCont q.1 q.2 (E.piece q.1 u) (E.piece q.2 v))
      (actualPointAssemblyMajor_summable E m C u v) (fun q x=>actualPointAssemblyTerm_bound E m C hC B hB x u v q)
  m:=m
  C:=C
  nonneg:=hC
  block:=B
  growth:=hB
  resolve x u v:=by
    classical
    change Tendsto (fun n:ℕ=>∑ j∈range n,∑ k∈range n,actualPointAssemblyTerm E B x u v (j,k)) atTop
      (𝓝 (∑' q,actualPointAssemblyTerm E B x u v q))
    have hF:Tendsto (fun n:ℕ=>(range n,range n)) atTop atTop:=
      (by rw [←prod_atTop_atTop_eq]; exact tendsto_finset_range.prodMk tendsto_finset_range)
    have hR:=tendsto_finset_prod_atTop.comp hF
    simpa only [Function.comp_def,Finset.sum_product] using
      ((actualPointAssemblyTerm_summable E m C hC B hB x u v).hasSum.comp hR)

#print axioms XuGap.actualRNPointRead
#print axioms XuGap.actualRNPointForm
end XuGap
