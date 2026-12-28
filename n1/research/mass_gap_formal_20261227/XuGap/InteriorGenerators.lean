import XuGap.InteriorSymbols

/-!
# Identifying both powers of every momentum on a full energy band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {j : Fin 4} {G : Module.End ℂ S.resolution.smooth}
  {E : ℝ}

theorem IsTranslationGenerator.full_cut (h : IsTranslationGenerator S j G)
    (he : 0 ≤ E) (x : H) :
    (G ⟨S.cut E x,S.cut_smooth _ _⟩ : H) = S.read (momentumSymbol j E) x := by
  apply tendsto_nhds_unique (S.cut_tendsto (G ⟨S.cut E x,S.cut_smooth _ _⟩))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop E)] with n hn
  rw [h n (he.trans hn)]
  change _ = S.read (momentumSymbol j n) (S.cut E x)
  rw [← ContinuousLinearMap.mul_apply,JointSpectrum.cut,← S.mul (momentum_bounded _ _)
    (energySymbol_bounded _)]
  suffices eq : (fun p => momentumSymbol j n p * energySymbol E p) = momentumSymbol j E by rw [eq]
  funext p
  by_cases hp : p.1 ≤ E
  · simp [momentumSymbol,energySymbol,hp,hp.trans hn]
  simp [momentumSymbol,energySymbol,hp]

theorem IsTranslationGenerator.on_band (h : IsTranslationGenerator S j G)
    (he : 0 ≤ E) (v : S.resolution.smooth) (hv : S.cut E v = (v:H)) :
    S.cut E (G v) = (G v : H) := by
  rw [h E he,← h.full_cut he]
  congr 1
  exact congrArg G (Subtype.ext hv)

theorem IsTranslationGenerator.squared (h : IsTranslationGenerator S j G)
    (he : 0 ≤ E) (x : H) :
    ((G^2) ⟨S.cut E x,S.cut_smooth _ _⟩ : H) =
      S.read (fun p => momentumSymbol j E p * momentumSymbol j E p) x := by
  let v : S.resolution.smooth := ⟨S.cut E x,S.cut_smooth _ _⟩
  have hv : S.cut E v = (v : H) := (S.cut_band E).idem _
  rw [pow_two,Module.End.mul_apply,S.mul (momentum_bounded _ _) (momentum_bounded _ _),
    ContinuousLinearMap.mul_apply,← h.full_cut he x]
  change (G (G v) : H) = S.read _ (G v)
  exact (h.on_band he _ (h.on_band he v hv)).symm.trans (h E he _)

#print axioms XuGap.IsTranslationGenerator.full_cut
#print axioms XuGap.IsTranslationGenerator.on_band
#print axioms XuGap.IsTranslationGenerator.squared

end XuGap
