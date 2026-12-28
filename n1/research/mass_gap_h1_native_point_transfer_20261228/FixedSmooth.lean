import D4Bridge.FixedRadius

/-! Invert the same compact root multiplier on every small energy band.
The energy threshold may depend on the test and the relative radius. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {o : H} {a b : ℝ}
    {X Y : ℝ → ℝ → H →L[ℂ] H}

variable [CompleteSpace H] (T : ShellTranslations P o) (d : CompactTransfer)

omit [CompleteSpace H] in
theorem fixed_smooth (h : X ∈ fixedRadius H a b) : T.smooth d X ∈ fixedRadius H a b := by
  apply fixed_transfer h (shellCost_nonneg d.test)
  intro E _ _ s _ _
  change ‖shellRead d.test 1 (fun x => T.shift E x (X E s))‖ ≤ _
  apply shellRead_norm
  intro x
  simpa only [one_mul] using (T.shift E x).le_of_opNorm_le (T.norm E x) (X E s)

theorem fixed_unroot {v : ℂ} {w : Momentum} {B : ℝ → Momentum → H →L[ℂ] H}
    (χ : CompactTransfer)
    (hd : ∀ k : Momentum, ‖k‖ ≤ 1/2 → d.test k * rootFactor v ⟪k,w⟫_ℝ = 1)
    (hb : T.Carries B)
    (h : (fun E s => shellRead (χ.root v ((s*E) • w)).test (s*E) (B E) - X E s)
      ∈ fixedRadius H a b) :
    (fixedRadius H a b).mkQ (fun E s => shellRead χ.test (s*E) (B E)) =
      (fixedRadius H a b).mkQ (T.smooth d X) := by
  apply (Submodule.Quotient.eq (fixedRadius H a b)).mpr
  apply fixed_eq (fixed_smooth T d h)
  intro E he hu s hs _
  obtain ⟨hB,U,ht⟩ := hb E he hu
  have e := U.unroot hB hd hu χ (mul_pos hs he)
  rw [ht] at e
  let Z := fun E s => shellRead (χ.root v ((s*E) • w)).test (s*E) (B E)
  change T.smooth d (Z-X) E s = _
  rw [map_sub,Pi.sub_apply,Pi.sub_apply]
  exact congrArg (fun A => A - T.smooth d X E s) e

#print axioms XuGap.NativeSchwartz.fixed_smooth
#print axioms XuGap.NativeSchwartz.fixed_unroot
end XuGap.NativeSchwartz
