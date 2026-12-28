import XuGap.FifthPower
import XuGap.VacuumCut

/-!
# Translation waves on a unit slice of the rescaled Hamiltonian

The wave is a partial isometry, with identity equal to the slice.
Spatial continuity is in operator norm on each such slice. Its
modulus is uniform in the physical energy E, by the future cone.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem JointSpectrum.future_cost {f : FourMomentum → ℂ} (hf : BoundedSymbol f)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ p : FourMomentum, ‖p.2‖ ≤ p.1 → ‖f p‖ ≤ C) :
    ‖S.read f‖ ≤ C := by
  let g (p : FourMomentum) := if ‖p.2‖ ≤ p.1 then f p else 0
  have hb (p) : ‖g p‖ ≤ C := by
    unfold g
    split
    · exact h _ ‹_›
    · rwa [norm_zero]
  have hg : BoundedSymbol g := ⟨Measurable.ite
    (measurableSet_le measurable_snd.norm measurable_fst) hf.1 measurable_const, C, hb⟩
  rw [S.congr hf hg (fun p hp => (if_pos hp).symm)]
  exact S.cost hg C hb

def rescaledMomentum (e : GapScale) (p : FourMomentum) :=
  (p.1 / (e:ℝ),(e:ℝ)⁻¹ • p.2)

theorem rescaled_future (e : GapScale) (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) :
    ‖(rescaledMomentum e p).2‖ ≤ (rescaledMomentum e p).1 := by
  have he := e.property.1
  change ‖(e:ℝ)⁻¹ • p.2‖ ≤ p.1 / (e:ℝ)
  rw [norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

def scaledSymbol (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) (p : FourMomentum) :=
  translationWave (t,x) (rescaledMomentum e p) * sliceSymbol j (rescaledMomentum e p)

theorem scaledSymbol_norm (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) (p : FourMomentum) :
    ‖scaledSymbol e j t x p‖ ≤ 1 := by
  rw [scaledSymbol,norm_mul,translationWave_norm,one_mul]
  exact slice_unit j _

theorem scaledSymbol_bounded (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :
    BoundedSymbol (scaledSymbol e j t x) := by
  have hm : Continuous (rescaledMomentum e) := by unfold rescaledMomentum; fun_prop
  exact ⟨(((translationWave_bounded (t,x)).product (slice_bounded j)).1.comp hm.measurable),
    1,scaledSymbol_norm e j t x⟩

theorem space_wave_difference (t : ℝ) (x y : Spatial) (p : FourMomentum) :
    ‖translationWave (t,x) p - translationWave (t,y) p‖ ≤ 2 * ‖x-y‖ * ‖p.2‖ := by
  have he := translationWave_add (t,y) (0,x-y) p
  rw [show (t,y) + ((0,x-y) : FourMomentum) = (t,x) by
    ext <;> simp] at he
  have hz : translationWave (0,x-y) p = timePhase ⟪x-y,p.2⟫_ℝ 1 := by
    simp [translationWave,timePhase]
  rw [he,← mul_sub_one, norm_mul, translationWave_norm, one_mul,hz]
  have h := phaseSlope_mul one_ne_zero ⟪x-y,p.2⟫_ℝ
  rw [Complex.ofReal_one,inv_one,one_mul] at h
  rw [← h,norm_mul,Complex.norm_real,mul_assoc]
  exact mul_le_mul (phaseSlope_le _ _) (norm_inner_le_norm (𝕜 := ℝ) (x-y) p.2) (norm_nonneg _) (by norm_num)

def JointSpectrum.sliceWave (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :=
  S.read (scaledSymbol e j t x)

theorem JointSpectrum.slice_contract (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :
    ‖S.sliceWave e j t x‖ ≤ 1 :=
  S.cost (scaledSymbol_bounded _ _ _ _) _ (scaledSymbol_norm _ _ _ _)

theorem JointSpectrum.slice_change (e : GapScale) (j : ℕ) (t : ℝ) (x y : Spatial) :
    ‖S.sliceWave e j t x - S.sliceWave e j t y‖ ≤ 2 * ‖x-y‖ * ((j:ℝ)+1) := by
  unfold JointSpectrum.sliceWave
  rw [← S.sub (scaledSymbol_bounded _ _ _ _) (scaledSymbol_bounded _ _ _ _)]
  apply S.future_cost ((scaledSymbol_bounded _ _ _ _).diff (scaledSymbol_bounded _ _ _ _))
    (by positivity)
  intro p hp
  by_cases h : (rescaledMomentum e p).1 ≤ (j:ℝ)+1
  · unfold scaledSymbol
    rw [← sub_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (slice_unit _ _)).trans ?_
    exact (space_wave_difference _ _ _ _).trans
      (mul_le_mul_of_nonneg_left ((rescaled_future e p hp).trans h) (by positivity))
  · simp only [scaledSymbol,sliceSymbol,h,and_false,if_false,mul_zero,sub_zero,norm_zero]
    positivity

theorem JointSpectrum.slice_cont (e : GapScale) (j : ℕ) (t : ℝ) :
    Continuous (S.sliceWave e j t) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => S.slice_change e j t y x) ?_
  have h : Continuous (fun y => 2 * ‖y - x‖ * ((j:ℝ) + 1)) := by fun_prop
  simpa using h.tendsto x

theorem JointSpectrum.wave_origin (e : GapScale) : S.sliceWave e 0 0 0 = S.cut e := by
  apply congrArg S.read
  funext p
  have h := e.property.1
  simp [scaledSymbol,translationWave,timePhase,rescaledMomentum,sliceSymbol,
    energySymbol,div_le_one h]

theorem JointSpectrum.wave_ground {Ω : H} (hg : S.cut 0 Ω = Ω)
    (e : GapScale) (t : ℝ) (x : Spatial) : S.sliceWave e 0 t x Ω = Ω := by
  have he : S.sliceWave e 0 t x * S.cut 0 = S.cut 0 := by
    unfold JointSpectrum.sliceWave JointSpectrum.cut
    rw [← S.mul (scaledSymbol_bounded _ _ _ _) (energySymbol_bounded _)]
    apply S.congr ((scaledSymbol_bounded _ _ _ _).product (energySymbol_bounded _))
      (energySymbol_bounded _)
    intro p hp
    by_cases h : p.1 ≤ 0
    · have hz : p = 0 := Prod.ext (by change p.1 = 0; linarith [norm_nonneg p.2])
        (norm_eq_zero.mp (le_antisymm (hp.trans h) (norm_nonneg _)))
      simp [hz,scaledSymbol,translationWave,timePhase,rescaledMomentum,sliceSymbol]
    · simp [energySymbol,h]
  simpa only [ContinuousLinearMap.mul_apply,hg] using
    congrArg (fun B : H →L[ℂ] H => B Ω) he

#print axioms XuGap.JointSpectrum.future_cost
#print axioms XuGap.rescaled_future
#print axioms XuGap.scaledSymbol_norm
#print axioms XuGap.scaledSymbol_bounded
#print axioms XuGap.space_wave_difference
#print axioms XuGap.JointSpectrum.slice_contract
#print axioms XuGap.JointSpectrum.slice_change
#print axioms XuGap.JointSpectrum.slice_cont
#print axioms XuGap.JointSpectrum.wave_origin
#print axioms XuGap.JointSpectrum.wave_ground

end XuGap
