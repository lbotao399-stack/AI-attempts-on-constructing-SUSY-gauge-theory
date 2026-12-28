import XuGap.ActualPointWindowEq13
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)
theorem actualEnergyWindows_disjoint (e:ℝ) (he:0<e) (j k:ℕ) (h:j+2≤k∨k+2≤j) :
    actualEnergyWindow S e j * actualEnergyWindow S e k=0 := by
  unfold actualEnergyWindow
  rw [← S.mul (actualEnergyWindowSymbol_bounded e j) (actualEnergyWindowSymbol_bounded e k)]
  rw [← zero_smul ℂ (1 : H →L[ℂ] H), ← S.constant 0]
  apply S.congr ((actualEnergyWindowSymbol_bounded e j).product (actualEnergyWindowSymbol_bounded e k))
    ⟨measurable_const,0,fun _=>by simp⟩
  intro q hq
  unfold actualEnergyWindowSymbol
  split_ifs with hj hk
  · rcases h with h|h
    · have hk0:k≠0:=by omega
      rcases hk.2 with h0|h0
      · contradiction
      have heq : e*(j+2:ℝ)≤e*k := mul_le_mul_of_nonneg_left (by exact_mod_cast h) he.le
      linarith
    · have hj0:j≠0:=by omega
      rcases hj.2 with h0|h0
      · contradiction
      have heq : e*(k+2:ℝ)≤e*j := mul_le_mul_of_nonneg_left (by exact_mod_cast h) he.le
      linarith
  all_goals simp

variable (e:ℕ→ℝ) (he:∀ n,0<e n)
variable (F:ℕ→Module.End ℂ S.resolution.smooth)
variable (hCut:∀ n (E:ℝ),0≤E→∀ x:S.resolution.smooth,
    S.cut (e n*E) (F n x)=(F n (originalSmoothCut S (e n*E) x):H))
include he hCut in
theorem actualDiagonal_windowCommute (n j:ℕ) (x:S.resolution.smooth) :
    actualRawWindowCore S (e n) j (F n x)=F n (actualRawWindowCore S (e n) j x) := by
  apply Subtype.ext
  rw [actualEnergyWindow_core_coe (e n) (he n).le j,actualEnergyWindow_eq S (e n) (he n).le j]
  unfold actualRawWindowCore
  by_cases hj:j=0
  · simp only [hj,if_true,sub_zero,LinearMap.sub_apply,LinearMap.zero_apply,map_zero]
    exact hCut n _ (by positivity) x
  · simp only [hj,if_false,ContinuousLinearMap.sub_apply,LinearMap.sub_apply,map_sub,Submodule.coe_sub]
    rw [hCut n _ (by positivity),hCut n _ (by positivity)]

variable {C:ℝ} (hC:0≤C) (d:ℕ)
variable (hBound:∀ n (E:ℝ),0≤E→∀ x:S.resolution.smooth,
    S.cut (e n*E) x=(x:H)→‖F n x‖≤C*(1+E)^d*‖x‖)
include he hCut hC hBound in
theorem actualDiagonal_rawEq13 :
    ActualRawEq13 S e F d := by
  intro N
  refine ⟨3^d*3^N*C,by positivity,fun n j k v=>?_⟩
  let Wj:=actualEnergyWindow S (e n) j
  let Wk:=actualEnergyWindow S (e n) k
  let x:=actualRawWindowCore S (e n) k v
  have hc : (x:H)=Wk v:=actualEnergyWindow_core_coe (e n) (he n).le k v
  have hp : S.cut (e n*(k+2)) x=(x:H) := by
    rw [hc,← ContinuousLinearMap.mul_apply,actualEnergyWindow_inside S (e n) (e n*(k+2)) (he n).le k le_rfl]
  by_cases hd:j+2≤k∨k+2≤j
  · have h:=congrArg (fun u:S.resolution.smooth=>(u:H)) (actualDiagonal_windowCommute S e he F hCut n j x)
    dsimp only at h
    rw [actualEnergyWindow_core_coe (e n) (he n).le j] at h
    change Wj (F n x)=(F n (actualRawWindowCore S (e n) j x):H) at h
    have h0:actualRawWindowCore S (e n) j x=0 := by
      apply Subtype.ext
      rw [actualEnergyWindow_core_coe (e n) (he n).le j,hc,← ContinuousLinearMap.mul_apply]
      change (actualEnergyWindow S (e n) j*actualEnergyWindow S (e n) k) v=_
      rw [actualEnergyWindows_disjoint S (e n) (he n) j k hd]
      rfl
    change ‖Wj (F n x)‖≤_
    rw [h,h0,map_zero,Submodule.coe_zero,norm_zero]
    positivity
  · have hjk: |(j:ℝ)-k|≤2 := by
      push_neg at hd
      apply abs_le.mpr
      constructor
      · have h : (k:ℝ)≤(j:ℝ)+1:=by exact_mod_cast (show k≤j+1 by omega)
        linarith
      · have h : (j:ℝ)≤(k:ℝ)+1:=by exact_mod_cast (show j≤k+1 by omega)
        linarith
    have hpow : (1+|(j:ℝ)-k|)^N≤(3:ℝ)^N:=pow_le_pow_left₀ (by positivity) (by linarith) _
    have hnorm : ‖x‖≤‖v‖ := by
      change ‖(x:H)‖≤_
      rw [hc]
      simpa using Wk.le_of_opNorm_le (actualEnergyWindow_contract S (e n) k) v
    have hG:=((hBound n ((k:ℝ)+2) (by positivity) x hp).trans
      (mul_le_mul_of_nonneg_left hnorm (by positivity)))
    have h0 : 1+(k:ℝ)+2≤3*(1+(j:ℝ)+k) := by linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]
    change ‖Wj (F n x)‖≤_
    have hW : ‖Wj (F n x)‖≤‖F n x‖ := by simpa using Wj.le_of_opNorm_le (actualEnergyWindow_contract S (e n) j) (F n x : H)
    refine (hW.trans hG).trans ?_
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity :0<(1+|(j:ℝ)-k|)^N)).2
    have hh:=mul_le_mul_of_nonneg_left hpow (by positivity :0≤C*(1+((k:ℝ)+2))^d*‖v‖)
    refine hh.trans ?_
    have hP:=pow_le_pow_left₀ (by positivity :0≤1+((k:ℝ)+2)) (show 1+((k:ℝ)+2)≤3*(1+(j:ℝ)+k) by linarith) d
    rw [mul_pow] at hP
    calc
      _ ≤ (C*(3^d*(1+(j:ℝ)+k)^d)*‖v‖)*3^N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hC) (norm_nonneg _)) (by positivity)
      _ = (3^d*3^N*C*(1+(j:ℝ)+k)^d*‖v‖) := by ring_nf

#print axioms XuGap.ActualUltraPreHilbert.actualEnergyWindows_disjoint
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_windowCommute
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_rawEq13
end ActualUltraPreHilbert
end XuGap
