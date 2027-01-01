import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {Q Z:Type} [Fintype Q]

theorem rawTopOriginalFinitePlaneAbs432 (f:Q→Z→ℝ)
    (h:∀q,Summable (fun z=>|f q z|)):
    Summable (fun p:Q×Z=>|f p.1 p.2|):=by
  apply (summable_prod_of_nonneg (fun p:Q×Z=>abs_nonneg (f p.1 p.2))).mpr
  exact ⟨h, (hasSum_fintype _).summable⟩

theorem rawTopOriginalFinitePlaneSeries432 (c:Q→Z→ℝ)(F:Q→Z→ℕ→ℝ)(w:ℝ)
    (ha:Summable (fun zk:(Q×Z)×ℕ=>‖c zk.1.1 zk.1.2*w^zk.2*F zk.1.1 zk.1.2 zk.2‖)) (k:ℕ):
    (∑'p:Q×Z,c p.1 p.2*w^k*F p.1 p.2 k)=
      w^k*∑'z:Z,∑q:Q,c q z*F q z k:=by
  let f:=fun p:Q×Z=>c p.1 p.2*w^k*F p.1 p.2 k
  have h:Summable (fun p:Q×Z=>‖f p‖):=
    ha.comp_injective (i:=fun p:Q×Z=>(p,k)) (fun _ _ hh=>congrArg Prod.fst hh)
  have hf:Summable f:=h.of_norm
  change (∑'p:Q×Z,f p)=_
  rw [hf.tsum_prod]
  have hswap : (∑' q:Q,∑' z:Z,f (q,z)) = ∑' z:Z,∑' q:Q,f (q,z) :=
    (Summable.tsum_comm (f:=fun q z=>f (q,z)) hf).symm
  rw [hswap]
  simp only [tsum_fintype,f]
  rw [←tsum_mul_left]
  apply tsum_congr
  intro z
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalFinitePlaneAbs432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalFinitePlaneSeries432
