import OriginalActualNativeAliasDenominator948

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.OriginalActualNativeFreeMatrix948
open OriginalActualFreeDFT948
noncomputable section
variable (n:ℕ) [NeZero n]

omit [NeZero n] in
theorem momentum_nonneg (b:Fin 4→Bool) (x y z w:Mesh n) (μ:Fin 4) :
    0≤nativeMomentum n b x y z w μ := by
  unfold nativeMomentum
  split <;> positivity

theorem momentum_lt (b:Fin 4→Bool) (x y z w:Mesh n) (μ:Fin 4) :
    nativeMomentum n b x y z w μ<2*Real.pi := by
  unfold nativeMomentum
  have hn:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hv : (((![x,y,z,w] μ).val:ℕ):ℝ)+1≤(n:ℝ) := by
    exact_mod_cast ZMod.val_lt (![x,y,z,w] μ)
  rw [div_lt_iff₀ hn]
  split <;> nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (show 0≤(n:ℝ)-((( ![x,y,z,w] μ).val:ℕ):ℝ)-1 by linarith)]

omit [NeZero n] in
theorem alias_nonneg (M:ℕ) (p:Fin 4→ℝ) (r:Fin 4→Fin M)
    (hp:∀ μ,0≤p μ) (μ:Fin 4) : 0≤aliasMomentum M p r μ := by
  unfold aliasMomentum
  have hh:=hp μ
  positivity

omit [NeZero n] in
theorem alias_lt (M:ℕ) (p:Fin 4→ℝ) (r:Fin 4→Fin M)
    (hM:0<M) (hp:∀ μ,p μ<2*Real.pi) (μ:Fin 4) : aliasMomentum M p r μ<2*Real.pi := by
  unfold aliasMomentum
  rw [div_lt_iff₀ (by exact_mod_cast hM : 0<(M:ℝ))]
  have hr : ((r μ).val:ℝ)+1≤(M:ℝ) := by exact_mod_cast (r μ).isLt
  linarith [hp μ,mul_nonneg Real.pi_pos.le (show 0≤(M:ℝ)-((r μ).val:ℝ)-1 by linarith)]

/-- Every actual canonical alias at a nonzero sampled momentum has
strictly positive denominator; the real symbol does not rely on a
totalized division by zero away from its original removable pole. -/
theorem actualAliasDenominator (M:ℕ) (hM:0<M) (b:Fin 4→Bool) (x y z w:Mesh n)
    (hnz:¬∀ μ,nativeMomentum n b x y z w μ=0) (r:Fin 4→Fin M) :
    0<Real.sqrt (omegaSquared (aliasMomentum M (nativeMomentum n b x y z w) r))+
      wilsonK (aliasMomentum M (nativeMomentum n b x y z w) r) := by
  apply denominator_pos
  · exact alias_nonneg M _ r (momentum_nonneg n b x y z w)
  · exact alias_lt M _ r hM (momentum_lt n b x y z w)
  · push_neg at hnz
    obtain ⟨μ,hμ⟩:=hnz
    refine ⟨μ,ne_of_gt ?_⟩
    unfold aliasMomentum
    apply div_pos
    · have hpos:=lt_of_le_of_ne (momentum_nonneg n b x y z w μ) (Ne.symm hμ)
      have hr : 0≤2*Real.pi*((r μ).val:ℝ):=by positivity
      linarith
    · exact_mod_cast hM

/-- The geometric ratio's only canonical exceptional denominator
is q=0, where its actual M>0 removable value is one. -/
theorem boxRatio_nonzeroDen (q:ℝ) (hlo:0≤q) (hhi:q<2*Real.pi) (hne:q≠0) :
    Real.sin (q/2)>0 :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [lt_of_le_of_ne hlo (Ne.symm hne)]) (by linarith)

end
end XuGap.OriginalActualNativeFreeMatrix948
#print axioms XuGap.OriginalActualNativeFreeMatrix948.actualAliasDenominator
#print axioms XuGap.OriginalActualNativeFreeMatrix948.boxRatio_nonzeroDen
