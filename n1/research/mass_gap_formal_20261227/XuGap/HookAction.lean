import XuGap.HookOrbit

/-!
# The measured charge action with its actual one-form coefficient
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {S : ℝ}
    {T : ShellTranslations P Ω} {F : HookFrame V}
    {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H} {A : CompressedSpinor H}
    {Q : Fin 2 → ℝ → H →L[ℂ] H} {c : ℂ}

variable (h : HookOrbit F T X A Q c) (χ : CompactTransfer) {E s : ℝ}

omit [CompleteSpace H] in
include h in
theorem HookOrbit.curl_test (he : 0 < E) (hu : E ≤ 1) (hs : 0 < s)
    (z : WeylPair) :
    T.curl A χ (spinUnit 0) (spinUnit 1) z E s =
      c • T.read χ.test (X (F.currentCurl z)) E s := by
  rw [ShellTranslations.curl,ShellTranslations.curlRead,h.current,h.current,
      HookFrame.currentCurl,map_sub,map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,
      Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
      Pi.sub_apply,Pi.sub_apply,h.derivative_test χ he hu hs,h.derivative_test χ he hu hs,
      smul_sub]

include h in
theorem HookOrbit.action_estimate (b : Fin 2) (z : WeylPair)
    (ha : ShellEstimate P Ω S 5 (3/2)
      (lowShell (fun E s => bandAct (Q b E) true
        (T.curl A χ (spinUnit 0) (spinUnit 1) z E s)))) :
    ShellEstimate P Ω S 5 (3/2) (lowShell (T.read χ.test (X (F.Q b (F.currentCurl z))))) := by
  have a := ha.const_smul c⁻¹
  rw [← map_smul] at a
  apply lowShell_congr a
  intro E he hu s hs _
  have e : E ≤ 1 := by linarith
  simp only [Pi.smul_apply,h.curl_test χ he e hs z,map_smul,inv_smul_smul₀ h.factor,
    h.charge_test χ he e b z s]

omit [CompleteSpace H] in
theorem shellClass_zero_iff {A : ℝ → ℝ → H →L[ℂ] H} :
    shellClass P Ω S 5 (3/2) A = 0 ↔ ShellEstimate P Ω S 5 (3/2) (lowShell A) := by
  simpa only [map_zero,sub_zero] using
    (shellClass_eq (P := P) (Ω := Ω) (S := S) (a := 5) (b := 3/2) (X := A) (Y := 0))

#print axioms XuGap.HookOrbit.curl_test
#print axioms XuGap.HookOrbit.action_estimate
#print axioms XuGap.shellClass_zero_iff

end XuGap
