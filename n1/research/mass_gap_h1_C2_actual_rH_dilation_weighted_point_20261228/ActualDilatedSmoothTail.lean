import XuGap.RealCutoff
import XuGap.ActualDilatedSpectrum
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
theorem actualSliceTail_power (m n:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p 2 ((S.resolution.input n).includeBand v-v)≤
      S.resolution.pieces.p (2+m) v/(1+(n:ℝ))^m:=by
  apply S.resolution.pieces.least
  intro j
  change (1+(j:ℝ))^2*‖S.resolution.band j (S.resolution.slice n v-(v:H))‖≤_
  rw [map_sub,S.resolution.band_slice]
  by_cases hj:j<n
  · rw [if_pos hj,sub_self,norm_zero,mul_zero];positivity
  · rw [if_neg hj,zero_sub,norm_neg]
    have h:=S.resolution.pieces.dom (2+m) j v
    rw [pow_add] at h
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ h
    have hn:1+(n:ℝ)≤1+(j:ℝ):=add_le_add_left (by exact_mod_cast le_of_not_gt hj) 1
    calc
      _≤(1+(j:ℝ))^2*‖S.resolution.pieces.piece j v‖*(1+(j:ℝ))^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (by positivity)
      _=_:=by ring
theorem actualCutTail_power (m n:ℕ) (hn:0<n) (v:S.resolution.smooth):
    ‖(v:H)-S.cut n v‖≤2*S.resolution.pieces.p (2+m) v/(1+(n:ℝ))^m:=by
  have h:=S.resolution.norm_bound ((S.resolution.input n).includeBand v-v)
  change ‖S.resolution.slice n v-(v:H)‖≤_ at h
  rw [←S.intervals n hn,norm_sub_rev] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (actualSliceTail_power S m n v) (by norm_num)).trans_eq (by ring))
theorem actualBand_cut_zero {j:ℕ} (hj:0<j) {e:ℝ} (he:e≤j):
    S.resolution.band j*S.cut e=0:=by
  change S.read (sliceSymbol j)*S.read (energySymbol e)=0
  rw [←S.mul (slice_bounded j) (energySymbol_bounded e)]
  have h:(fun p=>sliceSymbol j p*energySymbol e p)=(fun _=>0):=by
    funext p
    by_cases hp:p.1≤e
    · simp [sliceSymbol,energySymbol,hp,hj.ne',not_lt_of_ge (hp.trans he)]
    · simp [energySymbol,hp]
  rw [h,S.zero]
#print axioms XuGap.actualSliceTail_power
#print axioms XuGap.actualCutTail_power
#print axioms XuGap.actualBand_cut_zero
end XuGap
