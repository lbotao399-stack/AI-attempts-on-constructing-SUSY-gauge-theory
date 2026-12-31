import TargetAuxiliaryPositive.AuxiliaryPositive
import TargetReconstruction.Auxiliary.Two
import TargetReconstruction.Remaining
import TargetReconstruction.ProductInputs
import TargetProductBridge.ProductBridgeRoot

/-!
# Auxiliary-Free Root Theorems (`TargetNoAuxRoot`)

Composes our closed proof of `TargetReconstruction.AuxiliaryPositive`
(`TargetAuxiliaryPositive.auxiliaryPositive_proved`, closing PR `#2440`) with:
- PR `#2431` (`TargetReconstruction.rootFromRemaining`, `TargetReconstruction.reflectionFromComparison`),
- PR `#2474` (`TargetReconstruction.rootFromProducts`, `TargetReconstruction.ArrayCore.root`,
  `TargetReconstruction.positiveFromTwo`), and
- PR `#2534` (`TargetProductBridge.superYangMills_of_reducedCoreInputs`,
  `TargetProductBridge.superYangMills_of_arbitrarySchedule_array`)

to eliminate the `AuxiliaryPositive` premise completely from every root theorem.
-/

set_option autoImplicit false
noncomputable section

namespace TargetNoAuxRoot
open Filter Topology Matrix Complex Paper
open TargetReconstruction TargetAuxiliaryPositive TargetProductBridge
open scoped BigOperators ComplexConjugate

/-- Step 5 positivity without any `AuxiliaryPositive` premise (`#2474` `PositiveFromTwo`). -/
theorem positiveFromTwo_noAux
    (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (c : SU2 → ℝ)
    (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (S : Word V → ℂ)
    (β' u m : ℕ → ℕ → ℝ) (Y : ℕ → ∀ n, V → Test → GaugeField (N n * 2) → Grassmann (N n))
    (hd : 0 < d) (hc : IsCutoff c) (hN : ∀ᶠ n in atTop, Even (N n).val)
    (hu : ∀ t, ∀ᶠ n in atTop, 0 ≤ u t n)
    (hlim : ∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w)))
    (hp : PastFields d N Y) (hcmp : Compared o d c β N F β' u m Y) :
    Positive o d S :=
  TargetReconstruction.positiveFromTwo
    auxiliaryPositive_proved V o d c β N F S β' u m Y hd hc hN hu hlim hp hcmp

/-- Reflection positivity for raw labels from comparison alone (`#2431` `ReflectionFromComparison`),
with `AuxiliaryPositive` completely discharged. -/
theorem reflectionFromComparison_noAux
    (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (X : RawArray p N Z) (m : ℕ)
    (hc : IsCutoff c) (hp : 0 < p m) (heven : ∀ᶠ n in atTop, Even (N m n).val)
    (hcmp : X.Comparison c β m) (φ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ)
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S)
    (k : ℕ) (a : Fin k → ℂ) (w w' : Fin k → Word X.R)
    (hw : ∀ i, Separate (p m) (w i) ∧ ∀ e ∈ w i, ∀ x ∈ tsupport e.2, -(p m / 2) < x 3 ∧ x 3 < 0)
    (hr : ∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
      (w i) (w' i).reverse) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r :=
  TargetReconstruction.reflectionFromComparison
    auxiliaryPositive_proved c p N β Z X m hc hp heven hcmp φ S hφ hS k a w w' hw hr

/-- Direct root theorem on `#2431` (`RemainingInputs → SuperYangMills`), zero `AuxiliaryPositive`. -/
theorem rootFromRemaining_noAux : Nonempty RemainingInputs → Paper.SuperYangMills :=
  TargetReconstruction.rootFromRemaining auxiliaryPositive_proved

/-- Direct root theorem on `#2474` (`CoreInputs Products → SuperYangMills`), zero `AuxiliaryPositive`. -/
theorem rootFromProducts_noAux :
    Nonempty (CoreInputs fun a => a.Products) → Paper.SuperYangMills :=
  TargetReconstruction.rootFromProducts auxiliaryPositive_proved

/-- Single-array root theorem on `#2474`, zero `AuxiliaryPositive`. -/
theorem arrayCore_root_noAux
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    (A : ArrayCore c p N β e) (Q : A.Products) (zero : Tendsto e atTop (𝓝 0))
    (cutoff : IsCutoff c) (period : ∀ m, 0 < p m) (periods : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (coupling : ∀ m, Tendsto (β m) atTop atTop)
    (even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val) :
    Paper.SuperYangMills :=
  A.root auxiliaryPositive_proved Q zero cutoff period periods cells sites coupling even

/-- **Crowning thinnest root theorem (`#2440` + `#2474` + `#2534`)**:
zero `AuxiliaryPositive`, zero `ProductBounds`, zero `laws.derivative`, arbitrary fitted `β` schedule. -/
theorem superYangMills_of_reducedCoreInputs_noAux :
    Nonempty ReducedCoreInputs → Paper.SuperYangMills :=
  TargetProductBridge.superYangMills_of_reducedCoreInputs auxiliaryPositive_proved

/-- **Crowning single-array arbitrary-schedule root theorem (`#2440` + `#2474` + `#2534`)**:
zero `AuxiliaryPositive`, arbitrary `S : ArbitrarySchedule`, zero `ProductBounds`,
zero `laws.derivative`. -/
theorem superYangMills_of_arbitrarySchedule_array_noAux
    (S : ArbitrarySchedule) {e : ℕ → ℝ} (hzero : Tendsto e atTop (𝓝 0))
    (A : ReducedArrayCore S.c S.p S.N S.β e S.cutoff S.period S.periods S.sites S.coupling) :
    Paper.SuperYangMills :=
  TargetProductBridge.superYangMills_of_arbitrarySchedule_array auxiliaryPositive_proved S hzero A

end TargetNoAuxRoot
