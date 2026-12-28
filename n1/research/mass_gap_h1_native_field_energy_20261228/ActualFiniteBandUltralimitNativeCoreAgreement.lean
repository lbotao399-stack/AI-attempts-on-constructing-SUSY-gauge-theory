import XuGap.ActualFiniteBandUltralimitNativeFromWindows
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (B : NativeCutBlocks S e) (hp : ∀ n, 0 < e n)
    (m : ℕ)
    (h : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^m/(1+|(j:ℝ)-k|)^N)
theorem nativeActualRapidMap_aux_agreement (n : ℕ)
    (x : (actualJointSpectrum U S e he hp).resolution.smooth)
    (hx : scaledCut U S e he n (Nat.cast_nonneg n) x = (x:Hilbert U S e he)) :
    (nativeActualRapidMapFromWindows U S e he B hp m h).value
      (actualJointSpectrum U S e he hp).resolution x =
      (nativeActualLimitBlocks U S e he B).out n x := by
  let T := actualJointSpectrum U S e he hp
  let X := nativeActualLimitBlocks U S e he B
  let A := nativeActualRapidMapFromWindows U S e he B hp m h
  have hP : T.cut n x = (x:Hilbert U S e he) := by
    have hN := actualAuxCut_left_sandwich U S e he T
      (actualJointSpectrum_continuous U S e he hp) n (Nat.cast_nonneg n) hp
    calc
      _ = T.cut n (scaledCut U S e he n (Nat.cast_nonneg n) x) := by rw [hx]
      _ = _ := (DFunLike.congr_fun hN (x:Hilbert U S e he)).trans hx
  have hzero (k : ℕ) (hk : n+1 ≤ k) : T.resolution.band k x = 0 := by
    have hmul : T.resolution.band k * T.cut n = 0 := by
      change T.read (sliceSymbol k)*T.read (energySymbol n) = 0
      rw [← T.mul (slice_bounded k) (energySymbol_bounded _)]
      have hEq : (fun p => sliceSymbol k p*energySymbol n p) = fun _ => (0:ℂ) := by
        funext p
        by_cases hp' : p.1 ≤ (n:ℝ)
        · have h' : p.1 ≤ (k:ℝ) := hp'.trans (by exact_mod_cast (by omega : n≤k))
          have hk' : k ≠ 0 := by omega
          simp [sliceSymbol,energySymbol,hp',h',hk',not_lt_of_ge h']
        · simp [energySymbol,hp']
      rw [hEq,T.zero]
    rw [← hP,← ContinuousLinearMap.mul_apply,hmul,ContinuousLinearMap.zero_apply]
  have hsum : (∑ k ∈ Finset.range (n+1),T.resolution.band k x) = (x:Hilbert U S e he) := by
    have he' := T.resolution.exhaustive (x:Hilbert U S e he)
    have hc : ∀ᶠ r in atTop, (∑ k ∈ Finset.range r,T.resolution.band k x) =
        ∑ k ∈ Finset.range (n+1),T.resolution.band k x := by
      filter_upwards [eventually_ge_atTop (n+1)] with r hr
      symm
      apply Finset.sum_subset (Finset.range_mono hr)
      intro k hk hk'
      exact hzero k (by simpa using hk')
    exact (tendsto_nhds_unique (he'.congr' hc) tendsto_const_nhds).symm
  have hterm : ∀ k ∈ Finset.range (n+1), A.column k (T.resolution.band k x) =
      X.out (n+2) (T.resolution.band k x) := by
    intro k hk
    have hk0 := Finset.mem_range.1 hk
    have hk' : k+2 ≤ n+2 := by omega
    change X.out (k+2) (T.resolution.band k (T.resolution.band k x)) = _
    rw [T.resolution.diagonal,if_pos rfl,
      ← X.out_right hk',ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply]
    have hU := actualJointSpectrum_band_upper U S e he hp k
    rw [ContinuousLinearMap.mul_apply]
    congr 1
    simpa only [Nat.cast_add,Nat.cast_ofNat,ContinuousLinearMap.mul_apply] using DFunLike.congr_fun hU (x:Hilbert U S e he)
  have hcol : A.value T.resolution x = X.out (n+2) x := by
    unfold ActualRapidBandMap.value
    rw [tsum_eq_sum (s := Finset.range (n+1))]
    · rw [Finset.sum_congr rfl hterm,← map_sum,hsum]
    · intro k hk
      rw [hzero k (by simpa using hk),map_zero]
  rw [hcol]
  calc
    X.out (n+2) x = X.out (n+2) (scaledCut U S e he n (Nat.cast_nonneg n) x) := by rw [hx]
    _ = X.out n x := DFunLike.congr_fun (X.out_right (Nat.le_add_right n 2)) (x:Hilbert U S e he)


#print axioms XuGap.ActualUltraPreHilbert.nativeActualRapidMap_aux_agreement
end ActualUltraPreHilbert
end XuGap
