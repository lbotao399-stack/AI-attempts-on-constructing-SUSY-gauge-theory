import TargetBareDifferences.Energy
import TargetReconstruction.Auxiliary.Positive
import TargetReconstruction.Auxiliary.Words

/-! On a chosen grid these six tests recover the original OneArray with the same fitted columns. Rotation and reflection are derived before using any energy conclusions. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology Complex
open TargetProductBridge
open scoped SchwartzMap ComplexConjugate
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
open TargetBareTransport
open TargetBareClover (Wave waves reference)
variable {e : ℕ → ℝ} {F : Seeds}
open TargetBareClover (calibrate_id equivariant)

theorem usable_laws
    (h : IsBare X (family p N F) ι)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val)
    (b : bareBound p N c β (family p N F))
    (pr : probes p N c β Z (family p N F) reference)
    (words : ∀ m, Nonempty (X.WordComparison c β m))
    (all : ∀ φ T, StrictMono φ → bareLimit p N c β (family p N F) φ T → many p T) :
    NullReference X ι c β reference ∧
      ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → X.Laws S := by
  have marks := marked_probes h hc pr
  have null := ((joint_iff h hc hp).mpr ⟨b,marks⟩).2
  have rot := referenceFromNull _ _ _ _ _ _ X ι reference hc hp h
    (family_turns p N F) equivariant null
  refine ⟨null, fun φ S hφ hS => ⟨?_,?_,(bare_many_iff h hc marks).mpr all φ S hφ hS⟩⟩
  · exact rotationFromReference _ _ _ _ _ _ X ι hc hp h rot φ S hφ hS
  · intro m
    obtain ⟨C⟩ := words m
    exact reflectionFromWords Step05.auxiliaryPositive _ _ _ _ _ X m hc (hp m) (even m)
      C φ S hφ hS

theorem same_array
    {Y : RawArray p N (waves Z)} {κ : Bare →ₗ[ℂ] Y.R}
    (h : IsBare Y (family p N F) κ)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val) :
    (∃ a : OneArray c p N β e, a.Products ∧ a.Z = waves Z ∧
      a.mix = family p N F ∧ a.ref = TargetBareClover.reference) ↔ measured p N c β e Z F Y := by
  have hfix : IsBare Y (TargetBareClover.mixtures (family p N F)) κ := by
    rw [family_fixed]
    exact h
  have corr := TargetBareClover.physical (β := β) (e := e) hfix hc hp LinearMap.id
  rw [family_fixed,calibrate_id,TargetBareClover.tests,calibrate_id] at corr
  rw [corr,measured]
  refine and_congr_right fun _ => and_congr_right fun b => and_congr_right fun pr =>
    and_congr_right fun words => and_congr_right fun all => ?_
  obtain ⟨null,laws⟩ := usable_laws h hc hp even b pr words all
  exact same_energy h null (familyDiff p N F) hc hp hN hp' cells laws

end
end TargetBareDifferences

#print axioms TargetBareDifferences.usable_laws
#print axioms TargetBareDifferences.same_array
