import XuGap.TranslationWaves
noncomputable section
open Set MeasureTheory Filter Topology
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)

/-- Strong continuity of the actual unitary translation group implies
joint continuity on its vector argument, using its actual norm bound. -/
theorem actualTranslationJoint_continuous:Continuous (fun z:FourMomentum×H=>S.U z.1 z.2):=by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h1:Tendsto (fun x:FourMomentum×H=>‖x.2-z.2‖) (𝓝 z) (𝓝 0):=by
    simpa using ((continuous_snd.continuousAt (x:=z).tendsto.sub_const z.2).norm)
  have h2:Tendsto (fun x:FourMomentum×H=>‖S.U x.1 z.2-S.U z.1 z.2‖) (𝓝 z) (𝓝 0):=by
    have hc:=((S.U_strong z.2).comp continuous_fst).continuousAt (x:=z)
    simpa using hc.tendsto.sub_const (S.U z.1 z.2) |>.norm
  have hsum:Tendsto (fun x:FourMomentum×H=>‖x.2-z.2‖+‖S.U x.1 z.2-S.U z.1 z.2‖) (𝓝 z) (𝓝 0):=by
    simpa using h1.add h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _=>norm_nonneg _)
  intro x
  calc
    ‖S.U x.1 x.2-S.U z.1 z.2‖
        = ‖(S.U x.1 x.2-S.U x.1 z.2)+(S.U x.1 z.2-S.U z.1 z.2)‖:=by rw [sub_add_sub_cancel]
    _≤‖S.U x.1 x.2-S.U x.1 z.2‖+‖S.U x.1 z.2-S.U z.1 z.2‖:=norm_add_le _ _
    _≤_:=by
      rw [←map_sub]
      apply add_le_add_right
      exact ((S.U x.1).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (S.cost (translationWave_bounded _) 1 (fun p=>by rw [translationWave_norm])))

#print axioms XuGap.actualTranslationJoint_continuous
end XuGap
