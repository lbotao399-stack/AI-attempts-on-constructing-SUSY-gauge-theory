import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Isolated scalar source candidate: explicit c0 and mu choices
used by original native local owner theorem. No matrix/gap premise
or physical numerical cap is proved by these algebraic statements. -/
noncomputable section
namespace ActualFirstPrimitiveConstantSchedule432

def seedCoefficient (d bf k ao aT δ W:ℝ)(K:ℕ):ℝ:=
  min (d*δ^2) (min bf (min (k*W^2) (ao*aT^2)))/(8*(K+1:ℝ))

theorem seedCoefficient_pos (d bf k ao aT δ W:ℝ)(K:ℕ)
    (hd:0<d)(hb:0<bf)(hk:0<k)(ha:0<ao)(hat:0<aT)(hδ:0<δ)(hW:0<W):
    0<seedCoefficient d bf k ao aT δ W K:=by
  unfold seedCoefficient
  positivity

theorem seedCoefficient_caps (d bf k ao aT δ W cd κ cdc t tc:ℝ)(K:ℕ)
    (hd:0<d)(hb:0<bf)(hk:0<k)(ha:0<ao)(hat:0<aT)(hδ:0<δ)(hW:0<W)
    (hcd:d≤cd)(hκ:k≤κ)(hcdc:ao≤cdc)(ht:0≤t)(htc:aT*t≤tc):
    let c:=seedCoefficient d bf k ao aT δ W K
    c*(K+1:ℝ)≤cd*δ^2/4 ∧ c*(K+1:ℝ)≤bf/4 ∧
    c*(K+1:ℝ)≤κ*W^2/4 ∧ c*(K+1:ℝ)*t^2≤cdc*tc^2/4 := by
  let m:=min (d*δ^2) (min bf (min (k*W^2) (ao*aT^2)))
  have hm0:0≤m:=by dsimp [m]; positivity
  have h1:m≤d*δ^2:=min_le_left _ _
  have h2:m≤bf:=(min_le_right _ _).trans (min_le_left _ _)
  have h3:m≤k*W^2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4:m≤ao*aT^2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK:(K+1:ℝ)≠0:=by positivity
  have he:seedCoefficient d bf k ao aT δ W K*(K+1:ℝ)=m/8:=by
    unfold seedCoefficient m
    field_simp [hK]
  dsimp only
  rw [he]
  have hd':d*δ^2≤cd*δ^2:=mul_le_mul_of_nonneg_right hcd (sq_nonneg _)
  have hk':k*W^2≤κ*W^2:=mul_le_mul_of_nonneg_right hκ (sq_nonneg _)
  have ht0:0≤aT*t:=mul_nonneg hat.le ht
  have hs:(aT*t)^2≤tc^2:=(sq_le_sq₀ ht0 (ht0.trans htc)).2 htc
  have hv:ao*(aT*t)^2≤cdc*tc^2:=
    (mul_le_mul_of_nonneg_left hs ha.le).trans (mul_le_mul_of_nonneg_right hcdc (sq_nonneg _))
  have hh:=mul_le_mul_of_nonneg_right h4 (sq_nonneg t)
  have hm:=mul_nonneg hm0 (sq_nonneg t)
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  nlinarith only [hh,hm,hv]

def magnitudeCoefficient (ao aT bf k W Lfc Lnc:ℝ):ℝ:=
  min (ao*aT/4) (min (bf/(8*max 1 Lfc)) (k*W/(4*max 1 Lnc)))/2

theorem magnitudeCoefficient_pos (ao aT bf k W Lfc Lnc:ℝ)
    (ha:0<ao)(hat:0<aT)(hb:0<bf)(hk:0<k)(hW:0<W):
    0<magnitudeCoefficient ao aT bf k W Lfc Lnc:=by
  unfold magnitudeCoefficient
  positivity

end ActualFirstPrimitiveConstantSchedule432
