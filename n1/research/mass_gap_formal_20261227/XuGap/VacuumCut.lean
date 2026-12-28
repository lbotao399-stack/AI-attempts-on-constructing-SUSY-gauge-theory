import XuGap.FourGenerators
import XuGap.LastStep

/-!
# Uniqueness at the lower endpoint for every cutoff

The hypothesis is uniqueness among translation-invariant vectors.
Projection onto the invariant subspace and the uniqueness hypothesis
of the gap bootstrap are deduced without isolation of that subspace.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ENNReal
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem JointSpectrum.cut_kernel {e : ℝ} (he : 0 ≤ e) (v : H) (h : S.HP e v = 0) :
    S.cut e v = S.cut 0 v := by
  have hz := S.spectral e v
  rw [h,inner_zero_right,Complex.zero_re,ENNReal.ofReal_zero] at hz
  have hae := (setLIntegral_eq_zero_iff (measurableSet_le measurable_fst measurable_const)
    (ENNReal.measurable_ofReal.comp measurable_fst)).mp hz
  apply sub_eq_zero.mp
  have hf := (energySymbol_bounded e).diff (energySymbol_bounded 0)
  have hh : ‖S.read (fun p => energySymbol e p - energySymbol 0 p) v‖^2 = 0 := by
    rw [S.square hf]
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hae] with p hp
    rcases le_or_gt p.1 0 with hp0 | hp0
    · simp [energySymbol,hp0,hp0.trans he]
    · have ha : ¬ p.1 ≤ e := fun hle => (ENNReal.ofReal_pos.mpr hp0).ne' (hp hle)
      simp [energySymbol,ha,not_le.mpr hp0]
  rw [S.sub (energySymbol_bounded _) (energySymbol_bounded _),
    ContinuousLinearMap.sub_apply] at hh
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)

theorem JointSpectrum.cut_ground {v : H} (h : S.cut 0 v = v)
    {e : ℝ} (he : 0 ≤ e) : S.cut e v = v := by
  have h1 := congrArg (fun A : H →L[ℂ] H => A v) (S.nested he)
  have hc : Commute (S.cut 0) (S.cut e) := S.cut_comm (energySymbol_bounded _) e
  change (S.cut 0 * S.cut e) v = _ at h1
  rw [hc.eq,ContinuousLinearMap.mul_apply,h] at h1
  exact h1.trans h

theorem JointSpectrum.vacuum_projection (Ω : H) (hn : ‖Ω‖ = 1)
    (hg : S.cut 0 Ω = Ω)
    (unique : ∀ v, ⟪Ω,v⟫_ℂ = 0 → (∀ x, S.U (splitPosition x) v = v) → v = 0)
    (v : H) : S.cut 0 v = ⟪Ω,v⟫_ℂ • Ω := by
  apply sub_eq_zero.mp
  apply unique
  · rw [inner_sub_right,inner_smul_right,← (S.cut_band 0).hermitian,hg,
      inner_self_eq_norm_sq_to_K,hn]
    simp
  · intro x
    rw [map_sub,map_smul,S.fixed_of_ground ((S.cut_band 0).idem v),
      S.fixed_of_ground hg]

theorem JointSpectrum.only_vacuum (Ω : H) (hn : ‖Ω‖ = 1)
    (hg : S.cut 0 Ω = Ω)
    (unique : ∀ v, ⟪Ω,v⟫_ℂ = 0 → (∀ x, S.U (splitPosition x) v = v) → v = 0)
    (e : ℝ) (he : 0 < e) (v : H) (h : S.HP e v = 0) :
    S.cut e v ∈ Submodule.span ℂ ({Ω} : Set H) := by
  rw [S.cut_kernel he.le v h,S.vacuum_projection Ω hn hg unique]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton Ω))

theorem JointSpectrum.gap (Ω : H) (hn : ‖Ω‖ = 1)
    (hg : S.cut 0 Ω = Ω)
    (unique : ∀ v, ⟪Ω,v⟫_ℂ = 0 → (∀ x, S.U (splitPosition x) v = v) → v = 0)
    (a : ∀ n : Spatial, ‖n‖ = 1 → ∀ u : ℝ, 0 < u →
      Nonempty (SpectralMotion S (rapidityMap n u)))
    {d : ℝ} (hd : 0 < d) (hz : S.HP d = 0) :
    LinearMap.range (S.cut d).toLinearMap = Submodule.span ℂ ({Ω} : Set H) ∧
    ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 :=
  ⟨vacuum_range Ω (S.cut d) (S.HP d) (S.cut_ground hg hd.le)
      (S.only_vacuum Ω hn hg unique d hd) hz,
    S.mass_from_zero a hd hz⟩

#print axioms XuGap.JointSpectrum.cut_kernel
#print axioms XuGap.JointSpectrum.cut_ground
#print axioms XuGap.JointSpectrum.vacuum_projection
#print axioms XuGap.JointSpectrum.only_vacuum
#print axioms XuGap.JointSpectrum.gap

end XuGap
