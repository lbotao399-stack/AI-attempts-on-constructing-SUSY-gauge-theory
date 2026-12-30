import OriginalActualMixedHeldLog432
import OriginalActualMixedHeldScalarPrice432
import Mathlib.Tactic
/-! At every fixed order the exact selected held log jet costs only
a polynomial in selected cardinality and the same actual energy.
The volume never enters through an independent precision law. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedHeldLogPrice432
open OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsBudget432
 OriginalActualMixedPhysicalRowsFixedOrder432 OriginalActualMixedProducts432
 OriginalActualMixedHeldScalar432 OriginalActualMixedHeldLog432
 OriginalActualMixedHeldScalarPrice432 OriginalActualHeldScorePrice432
variable {M:Type*}{I H:Type}[Fintype I][Fintype H]

theorem actual_mixed_log_price (α:ℂ)(C Q:List M→Matrix I I ℝ)(Z:List M→I→ℝ)
    (j:H→List M→ℝ)(p:List M)(b:M)(K D V Jinv Jder:ℝ)(z:I→ℝ)
    (hC:∀u,u.length≤p.length+1→RC (C u) D)
    (hQ:∀u,u.length≤p.length+1→RC (Q u) K)
    (hV:0≤V)(hJinv:0≤Jinv)(hJder:0≤Jder)
    (hZ:∀u,u.length≤p.length+1→energy (Z u)≤V*(1+energy z))
    (hJi:∀h u,u.length≤p.length+1→|mixedScalarInv (j h) u|≤Jinv)
    (hJd:∀h u,u.length≤p.length+1→|j h u|≤Jder):
    ‖logJet α C Q Z j p b‖≤
      ((2:ℝ)^p.length*((Fintype.card I:ℝ)*K*D)/2+
       ‖α‖*(2:ℝ)^(p.length+1)*((2:ℝ)^(p.length+1)*K*V)+
       (Fintype.card H:ℝ)*(2:ℝ)^p.length*Jinv*Jder)*(1+energy z):=by
  have hz:0≤energy z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hK:0≤K:=(hQ [] (by simp)).nonneg
  have hD:0≤D:=(hC [] (by simp)).nonneg
  have ht:=actual_mixed_trace_price Q (fun u=>C (u++[b])) p K D
    (fun u hu=>hQ u (by omega)) (fun u hu=>hC (u++[b]) (by simp;omega))
  have hq:=actual_mixed_quadratic_price Q Z (p++[b]) K V z
      (fun u hu=>hQ u (by simpa using hu)) hV (fun u hu=>hZ u (by simpa using hu))
  have hh:|∑h:H,splitSum (fun u v=>mixedScalarInv (j h) u*j h (v++[b])) (splitMarks p)|≤
      (Fintype.card H:ℝ)*(2:ℝ)^p.length*Jinv*Jder:=by
    calc
      _≤∑h:H,|splitSum (fun u v=>mixedScalarInv (j h) u*j h (v++[b])) (splitMarks p)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_h:H,(2:ℝ)^p.length*(Jinv*Jder):=by
        apply Finset.sum_le_sum
        intro h _
        apply (splitSum_abs _ _).trans
        rw [←splitSum_const p (Jinv*Jder)]
        apply splitSum_mono
        intro uv huv
        have hlen:uv.1.length+uv.2.length=p.length:=by simpa using (splitMarks_order p uv huv).length_eq
        rw [abs_mul]
        exact mul_le_mul (hJi h uv.1 (by omega)) (hJd h (uv.2++[b]) (by simp;omega)) (abs_nonneg _) hJinv
      _=_:=by simp;ring
  unfold logJet
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  simp only [norm_mul,norm_div,norm_neg,norm_one,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  simp only [List.length_append,List.length_singleton] at hq
  have h1:=mul_le_mul_of_nonneg_left ht (show 0≤(1:ℝ)/2 by norm_num)
  have h2:=mul_le_mul_of_nonneg_left hq (norm_nonneg α)
  have hA:0≤(2:ℝ)^p.length*((Fintype.card I:ℝ)*K*D)/2:=by positivity
  have hH:0≤(Fintype.card H:ℝ)*(2:ℝ)^p.length*Jinv*Jder:=by positivity
  nlinarith [mul_nonneg hA hz,mul_nonneg hH hz]
end XuGap.OriginalActualMixedHeldLogPrice432
#print axioms XuGap.OriginalActualMixedHeldLogPrice432.actual_mixed_log_price
