import XuGap.ScaledWaves
noncomputable section
open Set Filter MeasureTheory Topology
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
/-- Original and selected spectrum both have the proven future support.
Convergence only on the future cone is sufficient, including compact
energy-cut approximants with no spurious spatial truncation. -/
theorem actualFutureStrong (f:ℕ→FourMomentum→ℂ) (g:FourMomentum→ℂ)
    (hf:∀ n,BoundedSymbol (f n)) (hg:BoundedSymbol g)
    (C:ℝ) (hC:0≤C) (hBound:∀ n p,‖p.2‖≤p.1→‖f n p-g p‖≤C)
    (hLim:∀ p,‖p.2‖≤p.1→Tendsto (fun n=>f n p) atTop (𝓝 (g p)))
    (v:H):Tendsto (fun n=>S.read (f n) v) atTop (𝓝 (S.read g v)):=by
  let cone:FourMomentum→Prop:=fun p=>‖p.2‖≤p.1
  let z:=fun (f:FourMomentum→ℂ) (p:FourMomentum)=>if cone p then f p else 0
  have hz (f:FourMomentum→ℂ) (hf:BoundedSymbol f):BoundedSymbol (z f):=by
    obtain ⟨hM,c,hb⟩:=hf
    refine ⟨Measurable.ite (measurableSet_le measurable_snd.norm measurable_fst) hM measurable_const,max c 0,?_⟩
    intro p
    unfold z
    split
    · exact (hb p).trans (le_max_left _ _)
    · rw [norm_zero];exact le_max_right _ _
  have hr (f:FourMomentum→ℂ) (hf:BoundedSymbol f):S.read (z f)=S.read f:=
    S.congr (hz f hf) hf (fun p hp=>if_pos hp)
  have hb:∀ n p,‖z (f n) p-z g p‖≤C:=by
    intro n p
    by_cases hp:cone p
    · simpa [z,hp] using hBound n p hp
    · simpa [z,hp] using hC
  have hT:∀ p,Tendsto (fun n=>z (f n) p) atTop (𝓝 (z g p)):=by
    intro p
    by_cases hp:cone p
    · simpa [z,hp] using hLim p hp
    · simp [z,hp]
  have ht:=S.strong (fun n=>z (f n)) (z g) (fun n=>hz _ (hf n)) (hz _ hg) hb hT v
  simpa only [hr _ hg,hr _ (hf _)] using ht
#print axioms XuGap.actualFutureStrong
end XuGap
