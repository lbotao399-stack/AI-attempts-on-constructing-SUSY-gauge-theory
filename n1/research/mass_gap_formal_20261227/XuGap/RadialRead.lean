import XuGap.LocalEvenFamily
import XuGap.CircleMotion

/-!
# Changing the units in the shell test without changing the physical cutoff
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {Ω : H} {E s t : ℝ}

def ShellTranslations.filterAt {P : ℝ → H →L[ℂ] H}
    (T : ShellTranslations P Ω) (f : 𝓢(Momentum,ℂ)) (E s : ℝ) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous {
    toFun := fun B => shellRead f (s*E) (fun x => T.shift E x B)
    map_add' := by
      intro B C
      simp only [shellRead,map_add,smul_add]
      exact integral_add ((T.regular E B).integrable _ (s*E))
        ((T.regular E C).integrable _ (s*E))
    map_smul' := by
      intro c B
      simp only [shellRead,RingHom.id_apply,map_smul,smul_comm _ c,integral_smul]
  } (shellCost f) (fun B => shellRead_norm f (s*E) (fun x =>
    ((T.shift E x).le_of_opNorm_le (T.norm E x) B).trans_eq (one_mul _)))

theorem ShellTranslations.filterAt_apply {P : ℝ → H →L[ℂ] H} (T : ShellTranslations P Ω)
    (f : 𝓢(Momentum,ℂ)) (E s : ℝ) (B : H →L[ℂ] H) :
    T.filterAt f E s B = shellRead f (s*E) (fun x => T.shift E x B) := rfl

theorem radial_shift (e : GapScale) (E s : ℝ) (x : Momentum) :
    (e:ℝ)⁻¹ • shellShift (s*E) x = shellShift (s*((e:ℝ)*E)) x := by
  rw [shellShift_apply,shellShift_apply,smul_smul]
  congr 1
  simp only [mul_inv_rev]
  ring

theorem JointSpectrum.scaled_read (S : JointSpectrum H) (hΩ : S.cut 0 Ω = Ω)
    (e : GapScale) (f : 𝓢(Momentum,ℂ)) (he : 0 < E) (s : ℝ)
    (c : ℂ) (B : H →L[ℂ] H) :
    shellRead f (s*E) (fun x => (S.rescale e).fullShift E x (c • B)) =
      c • (S.shellMotion hΩ).filterAt f ((e:ℝ)*E) s B := by
  rw [← map_smul,ShellTranslations.filterAt_apply]
  simp only [shellRead,S.rescale_shift e he,radial_shift]
  rfl

def radialScale (t : ℝ) (ht : 0 ≤ t) : GapScale :=
  ⟨exp (-t),exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

theorem radialScale_energy (ht : 0 ≤ t) (E : ℝ) :
    (radialScale t ht : ℝ) * E = E / exp t := by
  change exp (-t)*E = _
  rw [exp_neg,div_eq_mul_inv,mul_comm]

theorem JointSpectrum.radial_read (S : JointSpectrum H) (hΩ : S.cut 0 Ω = Ω)
    (ht : 0 ≤ t) (f : 𝓢(Momentum,ℂ)) (he : 0 < E) (s d : ℝ)
    (D : ℝ → H →L[ℂ] H) :
    shellRead f (s*(exp t*E)) (fun x => (S.rescale (radialScale t ht)).fullShift
      (exp t*E) x ((↑(exp t^d) : ℂ) • D ((radialScale t ht : ℝ)*(exp t*E)))) =
      (↑(exp t^d) : ℂ) • (S.shellMotion hΩ).filterAt f E s (D E) := by
  rw [S.scaled_read hΩ _ _ (mul_pos (exp_pos t) he),radialScale_energy,
    mul_div_cancel_left₀ _ (exp_pos t).ne']

#print axioms XuGap.ShellTranslations.filterAt_apply
#print axioms XuGap.radial_shift
#print axioms XuGap.JointSpectrum.scaled_read
#print axioms XuGap.radialScale_energy
#print axioms XuGap.JointSpectrum.radial_read

end XuGap
