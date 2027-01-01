import TargetOpenBridge.ChoiceSchedule
import TargetOpenBridge.BoardBounded
import TargetOpenBridge.DerivativeBridge
import TargetOpenBridge.ReducedRoot

/-!
# Verification Client (`TargetOpenBridge`)

Checks every headline theorem signature across `ChoiceSchedule`, `BoardBounded`,
`DerivativeBridge`, and `ReducedRoot` via `example`.
-/

set_option autoImplicit false
noncomputable section

namespace OpenBridgeClient
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.UniformOrder TargetReconstruction.Cells
open TargetActualBoard TargetExactClauses TargetOpenBridge
open scoped BigOperators SchwartzMap ContDiff

/-! ## 1. `TargetOpenBridge.ChoiceSchedule` -/

example (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) :
    ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → parityBlock Z m n l l' = 0 :=
  parityBlock_blocks Z

example {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    parityBlock Z = Z :=
  parityBlock_eq_self hZ

example : IsCutoff canonicalCutoff :=
  canonicalCutoff_isCutoff

example (m : ℕ) : 0 < step13Period m :=
  step13Period_pos m

example : Tendsto step13Period atTop atTop :=
  step13Period_tendsto

example : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, step13Period m = 2 * (H : ℝ) * ℓ :=
  step13Period_cells

example (m : ℕ) : Tendsto (fun n => (step13Sites m n : ℝ)) atTop atTop :=
  step13Sites_tendsto m

example (m : ℕ) : Tendsto (step13Beta m) atTop atTop :=
  step13Beta_tendsto m

example : CenteredRows step13Sites canonicalCutoff :=
  step13_centeredRows

example (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    Path canonicalCutoff step13Sites (fixedSpacing step13Period step13Sites) step13Beta Z :=
  step13_path Z hZ

example : Nonempty OpenChoiceSchedule :=
  step13_concrete_open_choices

example (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (φ : ℕ → ℕ) :
    depths φ (fixedSpacing p N) = fixedSpacing p (depths φ N) :=
  depths_fixedSpacing p N φ

/-! ## 2. `TargetOpenBridge.BoardBounded` -/

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (hJ : JointBudget c N (fixedSpacing p N) β Z) :
    ∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k →
      ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
        ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
          ‖latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l f‖ ≤
            B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f :=
  openBounded_of_jointBudget hJ

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c N (fixedSpacing p N) β Z) (hs : CenteredRows N c)
    (hOrd : MarkedOrders P) (hEven : EvenComparison P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CutoffLimits c (depths φ N) (fixedSpacing p (depths φ N)) (depths φ β) (depths φ Z) ∧
      BoundedProducts c (depths φ N) (fixedSpacing p (depths φ N)) (depths φ β) (depths φ Z) ∧
      JointBudget c (depths φ N) (fixedSpacing p (depths φ N)) (depths φ β) (depths φ Z) ∧
      (∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k →
        ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
          ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
            ‖latticeCorrelation (N := depths φ N m n) (p m / depths φ N m n)
                (depths φ β m n) c (depths φ Z m n) l f‖ ≤
              B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f) :=
  openBounded_of_markedOrders_evenComparison P hs hOrd hEven

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hB : X.Bounded c β) :
    (thinRawArray X φ).Bounded c (depths φ β) :=
  thinRawArray_bounded hφ hB

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlaws : ∀ φ' S, StrictMono φ' → X.CutoffLimit c β φ' S → X.Laws S) :
    ∀ φ' S, StrictMono φ' → (thinRawArray X φ).CutoffLimit c (depths φ β) φ' S →
      (thinRawArray X φ).Laws S :=
  thinRawArray_laws hφ hlaws

example {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (q : Index) (O : Observable N) :
    expectation β c (shiftObs q O) = expectation β c O :=
  actualBoard_expectation_shift β c q O

example {N : ℕ+} (μ : Fin 4) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (O : Observable N) :
    expectation β c (reflectObs μ O) = expectation β c O :=
  actualBoard_expectation_linear_reflection μ β hc O

example {N : ℕ+} {H m : ℕ} [NeZero H] {k : ℕ} {X : Type} [Finite X]
    {tag : X → Cell H} {ρ : Fin 4 → X → X}
    (B : ActualBoard N H m (hasTag tag) ρ) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ} {s : ℂ}
    (hf : ActualHomogeneousBounds B β c p b C E s)
    (hrp : ActualTwoVectorRP B β c)
    {a : Index → X} (ha : Board.Tiling H (hasTag tag) a)
    (hlayout : ∀ i, tag (a (rep i)) = i) :
    Certified H p b C E (expectation β c (B.obs a)) :=
  actualBoard_certified B β hc hf hrp ha hlayout

example {N : ℕ+} {H m : ℕ} [NeZero H] {k : ℕ} {X : Type} [Finite X]
    {tag : X → Cell H} {ρ : Fin 4 → X → X}
    (B : ActualBoard N H m (hasTag tag) ρ) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ} {s : ℂ}
    (hf : ActualHomogeneousBounds B β c p b C E s)
    (hrp : ActualTwoVectorRP B β c)
    {a : Index → X} (ha : Board.Tiling H (hasTag tag) a)
    (hlayout : ∀ i, tag (a (rep i)) = i)
    (hC : 0 ≤ C) (hr : 1 ≤ E * C) (hb : ∀ i, 0 ≤ b i) :
    ‖expectation β c (B.obs a)‖ ≤ (E * C) ^ k * ∏ i, b i :=
  actualBoard_uniform_expectation_bound B β hc hf hrp ha hlayout hC hr hb

example (S : OpenChoiceSchedule) (hOrd : MarkedOrders S.path) (hEven : EvenComparison S.path) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      ∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k →
        ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
          ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
            ‖latticeCorrelation (N := (S.thin hφ).N m n) ((S.thin hφ).p m / (S.thin hφ).N m n)
                ((S.thin hφ).β m n) (S.thin hφ).c ((S.thin hφ).Z m n) l f‖ ≤
              B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f :=
  S.openBounded_of_chessboard hOrd hEven

/-! ## 3. `TargetOpenBridge.DerivativeBridge` -/

example {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ)
    (hd : 0 < p m) (μ : Fin 4) (r r' : X.R)
    (hdiff : ∀ U : GaugeField (N m n * 2),
      X.Φ m n r' 0 U =
        ((N m n / p m : ℝ) : ℂ) •
          (stepGluino μ (X.Φ m n r 0 (stepLinks μ U)) - X.Φ m n r 0 U))
    (u u' : Word X.R) (f : Test) :
    X.value c β m n (u ++ (r', f) :: u') =
      X.value c β m n
        (u ++ (r, backwardDiffQuot (EuclideanSpace.single μ 1) (p m / N m n) f) :: u') :=
  rawArray_difference X c β m n hd μ r r' hdiff u u' f

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} (hD : RawDifference X)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hperiods : Tendsto p atTop atTop)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ}
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S)
    {k : ℕ} (i : Fin k) (μ : Fin 4) (r : Fin k → X.R) (g : Fin k → Test)
    (hIn : Bounds.InSpace k (fun j => tsupport (g j))) :
    ∀ᶠ m in atTop,
      S m (Bounds.word (Function.update r i (hD.D μ (r i))) g) =
        -S m (Bounds.word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
  cutoff_limit_derivative_of_rawDifference hD hc hp hN hperiods hφ hS i μ r g hIn

example {V : Type} [AddCommGroup V] [Module ℂ V]
    {W' : Word V → ℂ} {G : Points V} {d : Fin 4 → V →ₗ[ℂ] V}
    (hsmooth : ∀ k u, ContDiffOn ℝ ∞ (fun y => G k y u) {y | Function.Injective y})
    (hval : ∀ w, Disjoined w → W' w = value G w)
    (hsmear : ∀ k (i : Fin k) (μ : Fin 4) (u : Fin k → V) (g : Fin k → Test),
      Bounds.InSpace k (fun j => tsupport (g j)) →
      W' (Bounds.word (Function.update u i (d μ (u i))) g) =
        -W' (Bounds.word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))))) :
    ∀ μ v, Deriv.IsDerivative G μ v (d μ v) :=
  isDerivative_of_smeared_product_words hsmooth hval hsmear

example {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} (hD : RawDifference X)
    (hcutoff : IsCutoff c) (hperiod : ∀ m, 0 < p m)
    (hperiods : Tendsto p atTop atTop)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hlawsS : X.Laws S)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (d : Fin 4 → V →ₗ[ℂ] V)
    (π : X.R →ₗ[ℂ] V) (honto : Function.Surjective π)
    (hkernel : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0)
    (hrot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A, B) • r) = o.rot (A, B) (π r))
    (hstar : ∀ r, π (X.θ • r) = o.star (π r))
    (hlabel : ∀ u, π (X.b u) = timed j u)
    (hfaithful : ∀ u, timed j u = 0 → X.b u = 0)
    (W' : Word V → ℂ)
    (hlimit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    (M : Submodule ℂ V) (hmom : MomentumOn W' M) (happrox : Approximated W' M)
    (hproj : ∀ μ r, π (hD.D μ r) = d μ (π r)) :
    ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => pointsOf W' k
        (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i v))
        (pointsOf W' k x (Function.update u i (d μ v))) 0 :=
  limitData_derivative_of_rawDifference hD hcutoff hperiod hperiods hcells hsites
    hφ hψ hS hW hlawsS o j d π honto hkernel hrot hstar hlabel hfaithful
    W' hlimit M hmom happrox hproj

/-! ## 4. `TargetOpenBridge.ReducedRoot` -/

example (I : ParamReducedOpenInputs) : OpenInputs :=
  I.toOpenInputs

example (I : ReducedOpenInputs) : OpenInputs :=
  I.toOpenInputs

example : Nonempty ParamReducedOpenInputs → Paper.SuperYangMills :=
  superYangMills_of_paramReducedOpenInputs

example : Nonempty ReducedOpenInputs → Paper.SuperYangMills :=
  superYangMills_of_reducedOpenInputs

end OpenBridgeClient
