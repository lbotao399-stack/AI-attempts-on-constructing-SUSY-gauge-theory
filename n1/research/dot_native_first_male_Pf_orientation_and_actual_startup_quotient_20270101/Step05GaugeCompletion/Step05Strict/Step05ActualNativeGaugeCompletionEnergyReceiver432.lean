import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! Exact quadratic energy version of gauge completion. The receiver
needs only the reference physical quotient estimate, actual R/L/G
energy prices and same identity LR=G; no generic full Q0 floor
is assumed. All constants can be fixed before the period. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 100000
variable {I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]

def rawTopNativeSqEnergy432 {K:Type}[Fintype K](v:K→ℝ):ℝ:=∑i,(v i)^2

theorem rawTopNativeSqEnergyAdd432 {K:Type}[Fintype K](u v:K→ℝ):
    rawTopNativeSqEnergy432 (u+v)≤2*rawTopNativeSqEnergy432 u+2*rawTopNativeSqEnergy432 v:=by
  unfold rawTopNativeSqEnergy432
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (u i-v i)]

theorem rawTopNativeSqEnergySub432 {K:Type}[Fintype K](u v:K→ℝ):
    rawTopNativeSqEnergy432 (u-v)≤2*rawTopNativeSqEnergy432 u+2*rawTopNativeSqEnergy432 v:=by
  have hh:=rawTopNativeSqEnergyAdd432 u (-v)
  simpa [sub_eq_add_neg,rawTopNativeSqEnergy432] using hh

theorem rawTopNativeGaugeCompletionEnergyReceiver432(R:Matrix I J ℝ)(L:Matrix J I ℝ)(G:Matrix J J ℝ)
    (E:(I→ℝ)→ℝ)(K CR CL CG:ℝ)(hK:0≤K)(hCR:0≤CR)(hCL:0≤CL)(hCG:0≤CG)
    (hR:∀q,rawTopNativeSqEnergy432 (R*ᵥq)≤CR*rawTopNativeSqEnergy432 q)
    (hL:∀v,rawTopNativeSqEnergy432 (L*ᵥv)≤CL*rawTopNativeSqEnergy432 v)
    (hG:∀q,rawTopNativeSqEnergy432 q≤CG*rawTopNativeSqEnergy432 (G*ᵥq))
    (hLR:L*R=G)(hRef:∀v,∃q,rawTopNativeSqEnergy432 (v-R*ᵥq)≤K*E v):
    ∀v,rawTopNativeSqEnergy432 v≤(2+4*CR*CG*CL)*K*E v+4*CR*CG*rawTopNativeSqEnergy432 (L*ᵥv):=by
  intro v
  obtain ⟨q,hq⟩:=hRef v
  let w:=v-R*ᵥq
  have hw:v=w+R*ᵥq:=by unfold w; abel
  have he:G*ᵥq=L*ᵥv-L*ᵥw:=by rw [←hLR,←Matrix.mulVec_mulVec,show L*ᵥw=L*ᵥv-L*ᵥ(R*ᵥq) by unfold w;rw [Matrix.mulVec_sub]];abel
  have hqG:rawTopNativeSqEnergy432 q≤CG*(2*rawTopNativeSqEnergy432 (L*ᵥv)+2*CL*rawTopNativeSqEnergy432 w):=by
    have hb:rawTopNativeSqEnergy432 (G*ᵥq)≤2*rawTopNativeSqEnergy432 (L*ᵥv)+2*CL*rawTopNativeSqEnergy432 w:=by
      rw [he]
      refine (rawTopNativeSqEnergySub432 (L*ᵥv) (L*ᵥw)).trans ?_
      have hh:=hL w
      rw [mul_assoc]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hh (by norm_num:0≤(2:ℝ)))
    exact (hG q).trans (mul_le_mul_of_nonneg_left hb hCG)
  have hRq:rawTopNativeSqEnergy432 (R*ᵥq)≤CR*(CG*(2*rawTopNativeSqEnergy432 (L*ᵥv)+2*CL*rawTopNativeSqEnergy432 w)):=
    (hR q).trans (mul_le_mul_of_nonneg_left hqG hCR)
  calc
    _=rawTopNativeSqEnergy432 (w+R*ᵥq):=congrArg rawTopNativeSqEnergy432 hw
    _≤2*rawTopNativeSqEnergy432 w+2*rawTopNativeSqEnergy432 (R*ᵥq):=rawTopNativeSqEnergyAdd432 _ _
    _≤2*rawTopNativeSqEnergy432 w+2*(CR*(CG*(2*rawTopNativeSqEnergy432 (L*ᵥv)+2*CL*rawTopNativeSqEnergy432 w))):=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hRq (by norm_num:0≤(2:ℝ)))
    _=(2+4*CR*CG*CL)*rawTopNativeSqEnergy432 w+4*CR*CG*rawTopNativeSqEnergy432 (L*ᵥv):=by ring
    _≤_:=by
      have hcoeff:0≤2+4*CR*CG*CL:=by positivity
      have hh:=mul_le_mul_of_nonneg_left hq hcoeff
      change (2+4*CR*CG*CL)*rawTopNativeSqEnergy432 w≤(2+4*CR*CG*CL)*(K*E v) at hh
      exact (add_le_add hh (le_refl _)).trans_eq (by ring)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeCompletionEnergyReceiver432
