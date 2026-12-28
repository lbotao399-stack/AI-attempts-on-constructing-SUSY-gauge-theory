import XuGap.PhysicalDisplacement
import XuGap.CircleMotion

/-!
# A continuous linear map for each transfer test

This operator acts after compression on the entire pair. Its norm
bound allows it to pass through the finite log-radius integral.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap FourierTransform
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ → H →L[ℂ] H} {Ω : H} {S : JointSpectrum H} {E s : ℝ}

variable (T : ShellTranslations P Ω) (f : 𝓢(Momentum,ℂ)) (E s : ℝ)

def ShellTranslations.bandRead : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous ({
    toFun A := T.read f (fun _ => A) E s
    map_add' A B := by
      exact congrFun (congrFun (map_add (T.read f) (fun _ => A) (fun _ => B)) E) s
    map_smul' c A := by
      exact congrFun (congrFun (map_smul (T.read f) c (fun _ => A)) E) s
  } : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) (shellCost f) (by
    intro A
    exact shellRead_norm f (s*E) fun x => by
      simpa only [one_mul] using (T.shift E x).le_of_opNorm_le (T.norm E x) A)

omit [CompleteSpace H] in
theorem ShellTranslations.bandRead_apply (A : H →L[ℂ] H) :
    T.bandRead f E s A = shellRead f (s*E) (fun x => T.shift E x A) := rfl

omit [CompleteSpace H] in
theorem ShellTranslations.read_band (B : ℝ → H →L[ℂ] H) :
    T.read f B E s = T.bandRead f E s (B E) := rfl

theorem ShellTranslations.bandRead_map
    (L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) (A : H →L[ℂ] H)
    (h : ∀ x, T.shift E x (L A) = L (T.shift E x A)) :
    T.bandRead f E s (L A) = L (T.bandRead f E s A) := by
  rw [T.bandRead_apply,T.bandRead_apply,shellRead,shellRead,
    ← L.integral_comp_comm ((T.regular E A).integrable _ _)]
  simp only [h,map_smul]

#print axioms XuGap.ShellTranslations.bandRead_apply
#print axioms XuGap.ShellTranslations.read_band
#print axioms XuGap.ShellTranslations.bandRead_map

end XuGap
