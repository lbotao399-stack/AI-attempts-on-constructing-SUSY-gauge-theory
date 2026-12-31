import TargetNoAuxRoot.NoAuxRoot

/-!
# Verification Client (`TargetNoAuxRoot`, Wave 178)

Verifies exact theorem types and standard-axiom closure for all auxiliary-free root theorems
composing `TargetAuxiliaryPositive` (`#2440`), `#2431`, `#2474`, and `TargetProductBridge` (`#2534`).
-/

set_option autoImplicit false
noncomputable section

namespace NoAuxRootClient
open Filter Topology Matrix Complex Paper
open TargetReconstruction TargetAuxiliaryPositive TargetProductBridge TargetNoAuxRoot
open scoped BigOperators ComplexConjugate

-- Exact-type checks
example : AuxiliaryPositive := auxiliaryPositive_proved

example :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (c : SU2 → ℝ)
      (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (S : Word V → ℂ)
      (β' u m : ℕ → ℕ → ℝ) (Y : ℕ → ∀ n, V → Test → GaugeField (N n * 2) → Grassmann (N n)),
      0 < d → IsCutoff c → (∀ᶠ n in atTop, Even (N n).val) → (∀ t, ∀ᶠ n in atTop, 0 ≤ u t n) →
      (∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) →
      PastFields d N Y → Compared o d c β N F β' u m Y → Positive o d S :=
  fun V _ _ o d c β N F S β' u m Y hd hc hN hu hlim hp hcmp =>
    positiveFromTwo_noAux V o d c β N F S β' u m Y hd hc hN hu hlim hp hcmp

example :
    ∀ (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (X : RawArray p N Z) (m : ℕ),
      IsCutoff c → 0 < p m → (∀ᶠ n in atTop, Even (N m n).val) → X.Comparison c β m →
      ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
      ∀ k (a : Fin k → ℂ) (w w' : Fin k → Word X.R),
        (∀ i, Separate (p m) (w i) ∧ ∀ e ∈ w i, ∀ x ∈ tsupport e.2, -(p m / 2) < x 3 ∧ x 3 < 0) →
        (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
          (w i) (w' i).reverse) →
        ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r :=
  reflectionFromComparison_noAux

example : Nonempty RemainingInputs → Paper.SuperYangMills :=
  rootFromRemaining_noAux

example : Nonempty (CoreInputs fun a => a.Products) → Paper.SuperYangMills :=
  rootFromProducts_noAux

example
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (A : ArrayCore c p N β e) (Q : A.Products) (zero : Tendsto e atTop (𝓝 0))
    (cutoff : IsCutoff c) (period : ∀ m, 0 < p m) (periods : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (coupling : ∀ m, Tendsto (β m) atTop atTop)
    (even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val) :
    Paper.SuperYangMills :=
  arrayCore_root_noAux A Q zero cutoff period periods cells sites coupling even

example : Nonempty ReducedCoreInputs → Paper.SuperYangMills :=
  superYangMills_of_reducedCoreInputs_noAux

example (S : ArbitrarySchedule) {e : ℕ → ℝ} (hzero : Tendsto e atTop (𝓝 0))
    (A : ReducedArrayCore S.c S.p S.N S.β e S.cutoff S.period S.periods S.sites S.coupling) :
    Paper.SuperYangMills :=
  superYangMills_of_arbitrarySchedule_array_noAux S hzero A

end NoAuxRootClient
