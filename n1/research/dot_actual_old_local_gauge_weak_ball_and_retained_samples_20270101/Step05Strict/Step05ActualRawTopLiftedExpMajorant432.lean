import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Step17Source.Occupied.Marked

/-- Exact positive majorant for original lifted ell coefficient
Taylor Fubini. A real scalar coefficient price c(z) with true
canonical path length l(z) and the actual four-face factor
is summed before any finite-period target grouping. -/
theorem rawTopLiftedExpMajorant432 {I:Type*}(c:I→ℝ)(l:I→ℕ)
    (C B w u:ℝ)(hC:0≤C)(hB:0≤B)(hw:0≤w)
    (hu:2*w*B≤u)(hc:Summable fun z=>|c z| * Real.exp (u*l z)):
    Summable fun zk:I×ℕ=>
      |c zk.1| * C*((w*((2*(l zk.1:ℝ)+4)*B))^zk.2/(zk.2.factorial:ℝ)):=by
  let b:=fun z:I=>w*((2*(l z:ℝ)+4)*B)
  let G:=fun zk:I×ℕ=>|c zk.1| * C*((b zk.1)^zk.2/(zk.2.factorial:ℝ))
  have hb:∀z,0≤b z:=by intro z;dsimp [b];positivity
  have hG0:∀zk,0≤G zk:=by intro zk;dsimp [G];positivity
  have hGb:∀z,HasSum (fun k=>G (z,k)) (|c z| * C*Real.exp (b z)):=by
    intro z
    have he:=NormedSpace.expSeries_div_hasSum_exp (b z)
    rw [←Real.exp_eq_exp_ℝ] at he
    exact he.mul_left _
  change Summable G
  apply (summable_prod_of_nonneg hG0).2
  refine ⟨fun z=>(hGb z).summable,?_⟩
  apply Summable.of_nonneg_of_le (fun z=>tsum_nonneg fun k=>hG0 (z,k)) _
    (hc.mul_left (C*Real.exp (4*w*B)))
  intro z
  rw [(hGb z).tsum_eq]
  have hh:b z≤u*l z+4*w*B:=by
    have hz:=mul_le_mul_of_nonneg_right hu (show 0≤(l z:ℝ) by positivity)
    dsimp [b]
    linarith
  calc
    _≤|c z| * C*Real.exp (u*l z+4*w*B):=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by positivity)
    _=_:=by rw [Real.exp_add];ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopLiftedExpMajorant432
