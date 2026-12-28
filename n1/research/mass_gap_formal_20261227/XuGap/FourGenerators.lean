import XuGap.MomentumSymbols

/-!
# Infinitesimal generators on the common smooth domain

All four lower components act on the same vectors. We first identify
the difference quotient on each bounded band, then exhaust H, then
take the strong derivative with a bounded scalar dominating function.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem JointSpectrum.congr {f g : FourMomentum → ℂ} (hf : BoundedSymbol f)
    (hg : BoundedSymbol g) (h : ∀ p : FourMomentum, ‖p.2‖ ≤ p.1 → f p = g p) :
    S.read f = S.read g := by
  apply ContinuousLinearMap.ext
  intro v
  have he := S.future_zero (hf.diff hg) (fun p hp => sub_eq_zero.mpr (h p hp)) v
  rw [S.sub hf hg,ContinuousLinearMap.sub_apply] at he
  exact sub_eq_zero.mp he

theorem JointSpectrum.cut_comm {f : FourMomentum → ℂ} (hf : BoundedSymbol f) (e : ℝ) :
    Commute (S.read f) (S.cut e) := by
  change S.read f * S.read (energySymbol e) = S.read (energySymbol e) * S.read f
  rw [← S.mul hf (energySymbol_bounded _), ← S.mul (energySymbol_bounded _) hf]
  exact congrArg S.read (funext fun _ => mul_comm _ _)

theorem JointSpectrum.constant (z : ℂ) : S.read (fun _ => z) = z • (1 : H →L[ℂ] H) := by
  have h : BoundedSymbol (fun _ => 1) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  simpa only [mul_one,S.one] using S.scale z h

theorem JointSpectrum.zero_energy (x : FourMomentum) :
    S.U x * S.cut 0 = S.cut 0 := by
  unfold JointSpectrum.U JointSpectrum.cut
  rw [← S.mul (translationWave_bounded _) (energySymbol_bounded _)]
  apply S.congr ((translationWave_bounded _).product (energySymbol_bounded _))
    (energySymbol_bounded _)
  intro p hp
  by_cases h : p.1 ≤ 0
  · have hz : p = 0 := Prod.ext (by change p.1 = 0; linarith [norm_nonneg p.2])
      (norm_eq_zero.mp (le_antisymm (hp.trans h) (norm_nonneg _)))
    simp [hz,translationWave,timePhase]
  · simp [energySymbol,h]

theorem JointSpectrum.fixed_of_ground {v : H} (h : S.cut 0 v = v) (x : FourMomentum) :
    S.U x v = v := by
  have h1 := congrArg (fun A : H →L[ℂ] H => A v) (S.zero_energy x)
  simpa only [ContinuousLinearMap.mul_apply,h] using h1

def IsTranslationGenerator (j : Fin 4) (G : Module.End ℂ S.resolution.smooth) : Prop :=
  ∀ e, 0 ≤ e → ∀ v : S.resolution.smooth,
    S.cut e (G v) = S.read (momentumSymbol j e) v

variable {S} {G : Module.End ℂ S.resolution.smooth} {j : Fin 4}

theorem IsTranslationGenerator.energy (h : IsTranslationGenerator S 0 G)
    (e : ℝ) (he : 0 ≤ e) (v : S.resolution.smooth) : S.cut e (G v) = S.HP e v := by
  rw [h e he]
  apply congrArg (fun A : H →L[ℂ] H => A v)
  apply S.congr (momentum_bounded _ _) (firstMoment_bounded _)
  intro p hp
  have ht : 0 ≤ p.1 := (norm_nonneg _).trans hp
  by_cases h' : p.1 ≤ e <;> simp [momentumSymbol,firstMoment,h',hp,component_zero,max_eq_left ht]

theorem IsTranslationGenerator.cutoff (h : IsTranslationGenerator S 0 G) :
    EnergyCut G S.cut := S.energyCut G h.energy

theorem IsTranslationGenerator.quotient (h : IsTranslationGenerator S j G)
    (v : S.resolution.smooth) {t : ℝ} (ht : t ≠ 0) :
    S.read (fun p => phaseSlope t (component j p)) (G v) =
      t⁻¹ • (S.U (t • coordinateAxis j) v - (v : H)) := by
  let f : FourMomentum → ℂ := fun p => phaseSlope t (component j p)
  let u := t • coordinateAxis j
  let k : FourMomentum → ℂ := fun p => ((t : ℂ)⁻¹ * (translationWave u p - 1))
  have hf : BoundedSymbol f := phaseSlope_bounded _ _
  have h₁ : BoundedSymbol (fun _ => 1) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  have ha := (translationWave_bounded u).diff h₁
  have hb : BoundedSymbol (fun _ => (t : ℂ)⁻¹) :=
    ⟨measurable_const,‖(t : ℂ)⁻¹‖,fun _ => le_rfl⟩
  have hk : BoundedSymbol k := hb.product ha
  have he : S.read k v = t⁻¹ • (S.U u v - (v : H)) := by
    unfold k
    rw [S.scale _ ha,S.sub (translationWave_bounded _) h₁,S.one,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
    rw [← Complex.ofReal_inv,Complex.coe_smul]
    rfl
  rw [← he]
  apply tendsto_nhds_unique (S.cut_tendsto (S.read f (G v)))
  refine (S.cut_tendsto (S.read k v)).congr' ?_
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
    ← (S.cut_comm hk _).eq,← (S.cut_comm hf _).eq,ContinuousLinearMap.mul_apply (S.read f),
    h _ (Nat.cast_nonneg n),← ContinuousLinearMap.mul_apply, ← S.mul hf (momentum_bounded _ _)]
  unfold JointSpectrum.cut
  rw [← S.mul hk (energySymbol_bounded _)]
  apply congrArg (fun A : H →L[ℂ] H => A v)
  apply S.congr (hk.product (energySymbol_bounded _)) (hf.product (momentum_bounded _ _))
  intro p hp
  by_cases hp' : p.1 ≤ n <;>
    simp [momentumSymbol,energySymbol,hp,hp',k,u,f,axis_wave,phaseSlope_mul ht]

theorem IsTranslationGenerator.derivative (h : IsTranslationGenerator S j G)
    (v : S.resolution.smooth) :
    HasDerivAt (fun t : ℝ => S.U (t • coordinateAxis j) v) (Complex.I • (G v : H)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hb : BoundedSymbol (fun _ => Complex.I) :=
    ⟨measurable_const,1,fun _ => Complex.norm_I.le⟩
  have ha (t : ℝ) (p : FourMomentum) : ‖phaseSlope t (component j p) - Complex.I‖ ≤ 3 := by
    have h1 := norm_sub_le (phaseSlope t (component j p)) Complex.I
    rw [Complex.norm_I] at h1
    linarith [phaseSlope_le t (component j p)]
  have hs := S.strong _ _ (fun t => phaseSlope_bounded t j) hb ha
    (fun p => phaseSlope_limit (component j p)) (G v)
  rw [S.constant,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [zero_add,zero_smul,S.U_zero,ContinuousLinearMap.one_apply] using
    (h.quotient v (show t ≠ 0 from ht))

#print axioms XuGap.JointSpectrum.congr
#print axioms XuGap.JointSpectrum.cut_comm
#print axioms XuGap.JointSpectrum.constant
#print axioms XuGap.JointSpectrum.zero_energy
#print axioms XuGap.JointSpectrum.fixed_of_ground
#print axioms XuGap.IsTranslationGenerator.energy
#print axioms XuGap.IsTranslationGenerator.cutoff
#print axioms XuGap.IsTranslationGenerator.quotient
#print axioms XuGap.IsTranslationGenerator.derivative

end XuGap
