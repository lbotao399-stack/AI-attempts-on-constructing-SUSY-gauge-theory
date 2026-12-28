import WilsonReading
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-!
# Recover regular local coefficients by a bounded projection onto a finite span
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

def wilsonSynthesis (O : Fin n → E) : (Fin n → ℂ) →L[ℂ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => ∑ i, u i • O i
    map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,smul_smul] }

theorem wilson_projection (O : Fin n → E) :
    ∃ P : E →L[ℂ] (Fin n → ℂ), ∀ u,
      wilsonSynthesis O (P (wilsonSynthesis O u)) = wilsonSynthesis O u := by
  let f := (wilsonSynthesis O).toLinearMap
  let U := LinearMap.range f
  obtain ⟨p,hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional U
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨(LinearMap.toContinuousLinearMap g).comp p,?_⟩
  intro u
  have a : p (f u) = f.rangeRestrict u := hp (f.rangeRestrict u)
  change f (g (p (f u))) = f u
  rw [a]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict u))

theorem wilson_projected_word {Y : ℝ → E} (O : Fin n → E)
    (hi : ∀ t, 0 ≤ t → IntervalIntegrable Y volume 0 t)
    (u : ℝ → Fin n → ℂ) {C p : ℝ} (hp : 0 < p)
    (h : ∀ᶠ t in atTop, ‖Y t - wilsonSynthesis O (u t)‖ ≤ C * Real.exp (-p*t)) :
    ∃ (P : E →L[ℂ] (Fin n → ℂ)) (W : WilsonWord E),
      (∀ t, W.field t = Y t) ∧
      (∀ t, (∑ i, W.c i t • W.O i) = wilsonSynthesis O (P (Y t))) ∧
      (∀ fp, W.localPart fp = ∑ i, fp.value (fun t => P (Y t) i) • O i) ∧
      (∀ i t, 0 ≤ t → IntervalIntegrable (fun s => P (Y s) i) volume 0 t) ∧
      (∀ a, wilsonSynthesis O (P (wilsonSynthesis O a)) = wilsonSynthesis O a) := by
  obtain ⟨P,hP⟩ := wilson_projection O
  let D := ContinuousLinearMap.id ℂ E - (wilsonSynthesis O).comp P
  have hs (t : ℝ) : D (wilsonSynthesis O (u t)) = 0 := by
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,hP,sub_self]
  have ctrl : ∀ᶠ t in atTop, ‖D (Y t)‖ ≤ ‖D‖ * C * Real.exp (-p*t) := by
    filter_upwards [h] with t ht
    have k := (D.le_opNorm (Y t - wilsonSynthesis O (u t))).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg D))
    rw [map_sub,hs,sub_zero,← mul_assoc] at k
    exact k
  have int {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F)
      (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable (fun s => L (Y s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact L.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hi t ht))
  let W : WilsonWord E :=
    ⟨n,fun i t => P (Y t) i,O,fun t => D (Y t),
      fun i => int ((ContinuousLinearMap.proj i).comp P),int D,wilson_measurable (int D),
      _,p,hp,ctrl⟩
  refine ⟨P,W,?_,fun _ => rfl,fun _ => rfl,W.local_c,hP⟩
  intro t
  change wilsonSynthesis O (P (Y t)) + (Y t - wilsonSynthesis O (P (Y t))) = Y t
  abel

#print axioms XuGap.EnergyUnits.wilson_projection
#print axioms XuGap.EnergyUnits.wilson_projected_word

end EnergyUnits
end XuGap
