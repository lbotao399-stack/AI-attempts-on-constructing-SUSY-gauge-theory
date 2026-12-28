import XuGap.CurlBound

/-!
# Uniform estimate for the curl on the full shell

The derivative contributes i times the physical transfer radius.
The choice of the two Weyl arguments fixes the order of the curl.
Taking either odd action gives the energy power five.
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {S : ℝ}
    {A : CompressedSpinor H} {v : ℂ} {w : Momentum}
    {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H}
    {T : ShellTranslations P Ω}

variable (hv : v ≠ 0)
    (hb : ∀ u, spinRay u 0 = 1 → T.Carries (T.orbit A u))
    (h : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → T.RootedGradient S A v w)
    (χ : CompactTransfer) (hc : 0 ∉ tsupport χ.f) (u y z : WeylPair)

include hv hb h hc in
theorem ShellTranslations.RootedGradient.curl :
    ShellEstimate P Ω S (9/2) (3/2) (lowShell (T.curl A χ u y z)) := by
  have b := (T.curl_estimate hv hb h χ hc u y z).derivative
  rw [show (7:ℝ)/2+1 = 9/2 by norm_num,show (1:ℝ)/2+1 = 3/2 by norm_num] at b
  apply b.congr
  intro E _ _ s _ _
  rw [lowShell_apply,lowShell_apply]
  split
  · rfl
  rw [smul_zero]

include hv hb h hc in
theorem ShellTranslations.RootedGradient.action (Q : ℝ → H →L[ℂ] H)
    (hq : ∀ E : ℝ, 0 < E → E ≤ 1 →
      ‖Q E‖ ≤ 2*√E ∧ Q E Ω = 0 ∧ Commute (P E) (Q E)) :
    ShellEstimate P Ω S 5 (3/2)
      (lowShell (fun E s => bandAct (Q E) true (T.curl A χ u y z E s))) := by
  have b := (ShellTranslations.RootedGradient.curl hv hb h χ hc u y z).variation Q true hq
  rw [show (9:ℝ)/2+1/2 = 5 by norm_num] at b
  apply b.congr
  intro E _ _ s _ _
  rw [lowShell_apply,lowShell_apply]
  split
  · rfl
  rw [map_zero]

variable {D : Submodule ℂ H} {U : Superalgebra D} {F : ℝ → H →L[ℂ] H}
    {r : EnergyCut (U.P 0) F}

theorem JointInterior.rooted_curl_action (J : JointInterior U r P)
    (o : D) (ho : U.P 0 o = 0) (i : Fin 2)
    {T : ShellTranslations P o} (hv : v ≠ 0)
    (hb : ∀ u, spinRay u 0 = 1 → T.Carries (T.orbit A u))
    (h : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → T.RootedGradient S A v w)
    (χ : CompactTransfer) (hc : 0 ∉ tsupport χ.f) (u y z : WeylPair) :
    ShellEstimate P o S 5 (3/2)
      (lowShell (fun E s => bandAct (U.bandQ r i E) true (T.curl A χ u y z E s))) ∧
    ShellEstimate P o S 5 (3/2)
      (lowShell (fun E s => bandAct (U.bandBar r i E) true (T.curl A χ u y z E s))) :=
  ⟨ShellTranslations.RootedGradient.action hv hb h χ hc u y z _
    (fun _ he _ => (J.charge_actions o ho i he).1),
   ShellTranslations.RootedGradient.action hv hb h χ hc u y z _
    (fun _ he _ => (J.charge_actions o ho i he).2)⟩


#print axioms XuGap.JointInterior.rooted_curl_action
end XuGap
#print axioms XuGap.ShellTranslations.RootedGradient.curl
#print axioms XuGap.ShellTranslations.RootedGradient.action
