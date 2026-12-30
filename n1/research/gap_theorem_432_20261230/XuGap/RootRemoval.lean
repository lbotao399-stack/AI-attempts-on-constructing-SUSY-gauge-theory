import XuGap.FixedInverse
import XuGap.ShellQuotient

/-!
# Removing a root in the quotient

Translations are common to the fields and the primitive. Their
action on the timelike vacuum read is contractive. This is the
only additional property needed for the strict bound.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {S a b : ℝ}
    {X Y : ℝ → ℝ → H →L[ℂ] H}

structure ShellTranslations (P : ℝ → H →L[ℂ] H) (Ω : H) where
  shift : ℝ → Momentum → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)
  continuous : ∀ E A, Continuous (fun x => shift E x A)
  norm : ∀ E x, ‖shift E x‖ ≤ 1
  vacuum : ∀ E x A, ‖P E (shift E x A Ω)‖ ≤ ‖P E (A Ω)‖

variable (T : ShellTranslations P Ω) (d : CompactTransfer)

theorem ShellTranslations.regular (E : ℝ) (A : H →L[ℂ] H) :
    RegularBand (fun x => T.shift E x A) := by
  refine ⟨T.continuous E A,‖A‖,fun x => ?_⟩
  simpa only [one_mul] using (T.shift E x).le_of_opNorm_le (T.norm E x) A

def ShellTranslations.smooth :
    (ℝ → ℝ → H →L[ℂ] H) →ₗ[ℂ] (ℝ → ℝ → H →L[ℂ] H) where
  toFun A E s := shellRead d.test 1 (fun x => T.shift E x (A E s))
  map_add' A B := by
    funext E s
    simp only [shellRead,Pi.add_apply,map_add,smul_add]
    exact integral_add ((T.regular E (A E s)).integrable _ 1)
      ((T.regular E (B E s)).integrable _ 1)
  map_smul' c A := by
    funext E s
    simp only [shellRead,Pi.smul_apply,RingHom.id_apply,map_smul,smul_comm _ c,integral_smul]

variable [CompleteSpace H]

theorem ShellTranslations.smooth_bound (h : ShellEstimate P Ω S a b X) :
    ShellEstimate P Ω S a b (T.smooth d X) := by
  have h' : ShellEstimate P Ω S (a+0) (b+0) (T.smooth d X) := by
    apply h.transport (shellCost_nonneg d.test)
    · intro E _ _ s _ _
      rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one]
      change ‖shellRead d.test 1 (fun x => T.shift E x (X E s))‖ ≤ _
      apply shellRead_norm
      intro x
      simpa only [one_mul] using (T.shift E x).le_of_opNorm_le (T.norm E x) (X E s)
    intro E _ _ s _ _
    rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one]
    change ‖P E (shellRead d.test 1 (fun x => T.shift E x (X E s)) Ω)‖ ≤ _
    rw [vacuumRead_shell (T.regular E _)]
    exact shellRead_norm d.test 1 (fun x => T.vacuum E x _)
  simpa only [add_zero] using h'

variable {w : Momentum} {v : ℂ} {B : ℝ → Momentum → H →L[ℂ] H}

def ShellTranslations.Carries (B : ℝ → Momentum → H →L[ℂ] H) : Prop :=
  ∀ E, 0 < E → E ≤ 1/8 → RegularBand (B E) ∧
    ∃ U : TransferBand E (B E), U.shift = T.shift E

theorem ShellTranslations.unroot (χ : CompactTransfer)
    (hd : ∀ k : Momentum, ‖k‖ ≤ 1/2 → d.test k * rootFactor v ⟪k,w⟫_ℝ = 1)
    (hb : T.Carries B)
    (h : ShellEstimate P Ω S a b
      (fun E s => shellRead (χ.root v ((s*E) • w)).test (s*E) (B E) - X E s)) :
    shellClass P Ω S a b (fun E s => shellRead χ.test (s*E) (B E)) =
      shellClass P Ω S a b (T.smooth d X) := by
  apply shellClass_eq.mpr
  apply lowShell_congr (T.smooth_bound d h).low
  intro E he hu s hs _
  obtain ⟨a',U,hs'⟩ := hb E he hu
  have e := U.unroot a' hd hu χ (mul_pos hs he)
  rw [hs'] at e
  let Y := fun E s => shellRead (χ.root v ((s*E) • w)).test (s*E) (B E)
  change T.smooth d (Y-X) E s = shellRead χ.test (s*E) (B E) - T.smooth d X E s
  rw [map_sub,Pi.sub_apply,Pi.sub_apply]
  exact congrArg (fun Z => Z - T.smooth d X E s) e

end XuGap
