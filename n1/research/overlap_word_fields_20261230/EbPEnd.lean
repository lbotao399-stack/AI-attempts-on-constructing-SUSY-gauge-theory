import EbPBoard
import EbPCost
import EbCEnd

/-! The only estimated inputs in the two-slab formulation are the two
chessboard diagonal rates. Their cost grows at order k + j₀ + 3. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap NNReal
open GoT GoT.Theory WordEstimate OsReflection WordShift SlabTransfer SlabCoefficients
namespace SlabDensity

theorem coefficient : CoefficientClaim := by
  intro I G C A D n k j₀ d p
  obtain ⟨a,b,h,u,v,z,_,e⟩ := p
  let R := D * (width n : ℝ)⁻¹ ^ (k+j₀+1)
  let Q := D * (width n : ℝ)⁻¹ ^ k
  refine ⟨fun _ => (j₀+3)+2,fun r => terms a b (width n) (h r) R Q (j₀+3),
    fun _ => factor k (j₀+3) * D * (scale n ^ (k+(j₀+3)))⁻¹,
    fun r => valid u v (width_pos n) (z r) _,fun r => total_cost a b (h r) d n k j₀,
    tendsto_const_nhds,fun j i => ?_⟩
  exact (e j i).congr (fun r => (same G C a b (width n) (h r) R Q (j₀+3) j i).symm)

theorem expansion : ExpansionClaim := by
  intro T I G C K a V
  obtain ⟨k,j,D,s,d,p⟩ := a V
  refine ⟨k+(j+3),factor k (j+3)*D,s,mul_nonneg (factor_pos _ _) d,fun f n => ?_⟩
  rw [mul_assoc (factor k (j+3)) D]
  exact coefficient G C _ _ n k j (mul_nonneg d (apply_nonneg _ _)) (p f n)

theorem bound : BoundClaim := by
  intro T B I C E G K s g u r a
  exact SlabCoefficients.bound B C E G K s g u r (expansion G C K a)

#print axioms SlabDensity.coefficient
#print axioms SlabDensity.expansion
#print axioms SlabDensity.bound
end SlabDensity
