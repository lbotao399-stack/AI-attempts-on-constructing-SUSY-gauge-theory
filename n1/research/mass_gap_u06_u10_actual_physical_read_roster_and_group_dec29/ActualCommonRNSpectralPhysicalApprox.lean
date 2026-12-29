import XuGap.ActualCommonRNSpectralCutApprox
import XuGap.TranslationWaves
noncomputable section
open Set Filter MeasureTheory Topology
open scoped CompactlySupported InnerProductSpace
namespace XuGap
/-- Deterministic compact approximation with uniform global bound and
literal eventual equality at every original physical momentum. -/
def ActualCompactApprox (f:FourMomentum→ℂ):Prop:=
  ∃ (c:ℕ→(C_c(FourMomentum,ℂ))) (C:ℝ),0≤C∧
    (∀ n p,‖c n p‖≤C)∧∀ p,‖p.2‖≤p.1→∀ᶠ n in atTop,c n p=f p

theorem actualCompactApprox_cont (f:FourMomentum→ℂ) (hf:Continuous f) (C:ℝ) (hc:∀ p,‖f p‖≤C):
    ActualCompactApprox f:=
  ⟨actualContinuousCompact f hf,C,(norm_nonneg (f 0)).trans (hc 0),
    actualContinuousCompact_cost f hf C hc,fun p _=>actualContinuousCompact_eventual f hf p⟩

theorem actualCompactApprox_cut (e:ℝ):ActualCompactApprox (energySymbol e):=by
  refine ⟨actualCutContinuousCompact (fun _=>1) continuous_const e,1,by norm_num,
    actualCutContinuousCompact_cost _ _ _ (fun _=>by simp) _ ,?_⟩
  intro p _
  simpa using actualCutContinuousCompact_eventual (fun _=>1) continuous_const e p

theorem ActualCompactApprox.sub {f g:FourMomentum→ℂ} (hf:ActualCompactApprox f) (hg:ActualCompactApprox g):
    ActualCompactApprox (fun p=>f p-g p):=by
  obtain ⟨a,C,hC,ha,haf⟩:=hf
  obtain ⟨b,D,hD,hb,hbf⟩:=hg
  refine ⟨fun n=>a n-b n,C+D,add_nonneg hC hD,?_ ,?_⟩
  · intro n p
    exact (norm_sub_le _ _).trans (add_le_add (ha n p) (hb n p))
  · intro p hp
    filter_upwards [haf p hp,hbf p hp] with n hn hn'
    change a n p-b n p=f p-g p
    rw [hn,hn']

theorem ActualCompactApprox.mul {f g:FourMomentum→ℂ} (hf:ActualCompactApprox f) (hg:ActualCompactApprox g):
    ActualCompactApprox (fun p=>f p*g p):=by
  obtain ⟨a,C,hC,ha,haf⟩:=hf
  obtain ⟨b,D,hD,hb,hbf⟩:=hg
  refine ⟨fun n=>a n*b n,C*D,mul_nonneg hC hD,?_ ,?_⟩
  · intro n p
    change ‖a n p*b n p‖≤C*D
    rw [norm_mul]
    exact mul_le_mul (ha n p) (hb n p) (norm_nonneg _) hC
  · intro p hp
    filter_upwards [haf p hp,hbf p hp] with n hn hn'
    change a n p*b n p=f p*g p
    rw [hn,hn']

theorem ActualCompactApprox.congrFuture {f g:FourMomentum→ℂ} (hf:ActualCompactApprox f) (h:∀ p,‖p.2‖≤p.1→f p=g p):
    ActualCompactApprox g:=by
  obtain ⟨c,C,hC,hB,hL⟩:=hf
  exact ⟨c,C,hC,hB,fun p hp=>(hL p hp).mono (fun n hn=>hn.trans (h p hp))⟩

theorem actualCompactApprox_wave (x:FourMomentum):ActualCompactApprox (translationWave x):=
  actualCompactApprox_cont (translationWave x) ((timePhase_cont 1).comp (by fun_prop)) 1 (fun p=>(translationWave_norm x p).le)

theorem actualCompactApprox_slice (j:ℕ):ActualCompactApprox (sliceSymbol j):=by
  by_cases h:j=0
  · subst j
    rw [slice_zero]
    exact actualCompactApprox_cut 1
  · apply ((actualCompactApprox_cut ((j:ℝ)+1)).sub (actualCompactApprox_cut j)).congrFuture
    intro p _
    have hj : (j:ℝ)≤(j:ℝ)+1:=by linarith
    by_cases hp:p.1≤(j:ℝ)
    · simp [energySymbol,sliceSymbol,h,hp,hp.trans hj,not_lt.mpr hp]
    · by_cases hq:p.1≤(j:ℝ)+1
      · simp [energySymbol,sliceSymbol,h,hp,hq,lt_of_not_ge hp]
      · simp [energySymbol,sliceSymbol,h,hp,hq]
#print axioms XuGap.actualCompactApprox_wave
#print axioms XuGap.actualCompactApprox_slice
#print axioms XuGap.ActualCompactApprox.mul
#print axioms XuGap.ActualCompactApprox.sub
end XuGap
