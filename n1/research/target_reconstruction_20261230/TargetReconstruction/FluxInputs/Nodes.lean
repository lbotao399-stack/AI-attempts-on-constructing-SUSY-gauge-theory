import TargetReconstruction.Statements.FluxInputs
import TargetReconstruction.WardInputs.Nodes

/-! # `WardFromFlux`: the steps in the coordinates of the target

`Commutes o T J D` is the graded commutator of the smeared time component `J` of the current with a field. The other statements use only this relation, the axioms `Wightman` and
`Regular`, and one number, the expectation of the variation of `o.star J`. -/

namespace TargetReconstruction.Flux
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## The flux through any surface -/

/-- The current `J` has no sources, for Euclidean correlations at different points. -/
def Conserved (G : Points V) (J : Fin 4 → V) : Prop :=
  ∀ k (i : Fin k) (u : Fin k → V) x, Function.Injective x → ∑ μ : Fin 4, (if μ = 3 then I else 1 : ℂ) *
    deriv (fun t : ℝ => G k (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i (J μ))) 0 = 0

/-- The labels after the current has passed the fields to the left of `i` and has met the field `i`. -/
def hit (o : Ops V) (D : V →ₗ[ℂ] V) {k : ℕ} (i : Fin k) (u : Fin k → V) : Fin k → V :=
  fun n => if n < i then o.par (u n) else if n = i then D (u n) else u n

/-- The flux with a smooth function `f` in place of a box: `f` is `1` near `x i` and `0` near the other points. -/
def Bump (o : Ops V) (G : Points V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V) : Prop :=
  ∀ k (u : Fin k → V) x, Function.Injective x → ∀ (i : Fin k) (f : Space → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ᶠ p in 𝓝 (x i), f p = 1) → (∀ n, n ≠ i → ∀ᶠ p in 𝓝 (x n), f p = 0) →
    -∑ μ : Fin 4, (if μ = 3 then 1 else -I : ℂ) * ∫ p, (fderiv ℝ f p (EuclideanSpace.single μ 1) : ℂ) * G (k+1) (Fin.cons p x) (Fin.cons (J μ) u) =
      G k x (hit o D i u)

/-- The limit of the flux through small boxes gives the flux through any surface. -/
def BumpNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), Euclidean o G → ∀ (J : Fin 4 → V) (D : V →ₗ[ℂ] V), Conserved G J →
    (∀ k (u : Fin k → V) x, Function.Injective x → ∀ i, Tendsto (fun r => boxFlux G J (x i) r x u) (𝓝[>] 0) (𝓝 (G k x (hit o D i u)))) →
    Bump o G J D

/-- The variation turns as the current does. -/
def RotationNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ),
    Euclidean o G → TargetLabels o o' j → (∀ α, Bump o G (fun μ => j (current z y μ (Fin.castAdd 2 α))) (δ α)) →
    ∀ A B : SL2, A.val ∈ unitaryGroup (Fin 2) ℂ → B.val ∈ unitaryGroup (Fin 2) ℂ → ∀ α v,
      IsNull G (o.rot (A,B) (δ α v) - ∑ β, (A⁻¹).val α β • δ β (o.rot (A,B) v))

/-- The current is odd, and so is its adjoint. -/
def OddNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ), TargetLabels o o' j →
    ∀ μ α, o.par (j (current z y μ α)) = -j (current z y μ α) ∧ o.par (o.star (j (current z y μ α))) = -o.star (j (current z y μ α))

/-! ## The commutator -/

/-- `h x = t(x₃) b(x₀,x₁,x₂)` with `t = 0` outside `[-τ,τ]`, `∫ t = 1`, and `b = 1` in the ball of radius `r`. -/
def IsProfile (τ r : ℝ) (h : Test) : Prop :=
  ∃ (t : ℝ → ℝ) (b : (Fin 3 → ℝ) → ℝ), (∀ s, τ < |s| → t s = 0) ∧ ∫ s, t s = 1 ∧ (∀ y, ∑ i, y i ^ 2 ≤ r ^ 2 → b y = 1) ∧ HasCompactSupport b ∧
    ∀ x, h x = t (x 3) * b fun i => x i.castSucc

/-- The graded commutator of the current with each field is the variation of the field, if the current is constant on a ball that is large enough. -/
def Commutes (o : Ops V) (T : Theory V) (J : V) (D : V →ₗ[ℂ] V) : Prop :=
  ∀ (τ ρ r : ℝ) (h f : Test), 0 ≤ τ → 0 ≤ ρ → τ + 2 * ρ < r → IsProfile τ r h → (∀ x ∈ tsupport f, ‖x‖ ≤ ρ) →
    ∀ v ψ, T.field J h (T.field v f ψ) - T.field (o.par v) f (T.field J h ψ) = T.field (D v) f ψ

/-- **Step 1.** -/
def CommuteNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), Euclidean o G → ∀ T : Theory V, Wightman o T → Regular T → Continues T G →
    ∀ (J : Fin 4 → V) (D : V →ₗ[ℂ] V), (∀ μ, o.par (J μ) = -J μ) → Conserved G J → Bump o G J D → Commutes o T (J 3) D

def AdjointCommuteNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → ∀ (J : V) (D : V →ₗ[ℂ] V), Commutes o T J D →
    Commutes o T (o.star J) (o.adjointVariation D)

def SectorCommuteNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V) (hT : Wightman o T), (∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F → ∀ (J : V) (D : V →ₗ[ℂ] V),
      Commutes o T J D → ∀ᵐ s ∂P, Commutes o (F s) J D

/-! ## The norm of the current on the vacuum -/

/-- The vacuum expectation of one field, a constant. -/
def number (T : Theory V) (v : V) : ℂ := T.continued (fun _ : Fin 1 => v) 0

/-- The square of the norms of `J(h) Ω` and of `J(h)* Ω`, for real `h`. -/
def size (o : Ops V) (T : Theory V) (Ω : T.domain) (J : V) (h : Test) : ℝ := ‖(T.field J h Ω : T.H)‖ ^ 2 + ‖(T.field (o.star J) h Ω : T.H)‖ ^ 2

/-- The square of the norms is local. It is the sum of a volume term, with the number, and of terms with two derivatives of the cutoff `c`. Here `q m` bounds the derivatives of `c` near the
lattice point `m`. -/
def LatticeNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T → ∀ (J : V) (D : V →ₗ[ℂ] V), o.par J = -J → Commutes o T J D →
    ∀ Ω : T.domain, (Ω:T.H) = T.vacuum → (number T (D (o.star J))).im = 0 ∧
      ∀ t : ℝ → ℝ, ContDiff ℝ ∞ t → HasCompactSupport t → ∫ s, t s = 1 → ∃ (C A : ℝ) (K : ℕ), 0 ≤ C ∧ 0 ≤ A ∧
        ∀ (c : (Fin 3 → ℝ) → ℝ), ContDiff ℝ ∞ c → HasCompactSupport c → ∀ q : (Fin 3 → ℤ) → ℝ, (Function.support q).Finite →
          (∀ m y, ‖y - fun i => (m i : ℝ)‖ ≤ A → ∀ l, 1 ≤ l → l ≤ K → ‖iteratedFDeriv ℝ l c y‖ ≤ q m) →
          ∀ h : Test, (∀ x, h x = t (x 3) * c fun i => x i.castSucc) →
            size o T Ω J h ≤ 2 * (number T (D (o.star J))).re * ∑ᶠ m : Fin 3 → ℤ, c (fun i => (m i : ℝ)) ^ 2 + C * ∑ᶠ m, q m ^ 2

/-- The number is not negative. -/
def PositiveNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T → ∀ (J : V) (D : V →ₗ[ℂ] V), o.par J = -J → Commutes o T J D →
    (number T (D (o.star J))).im = 0 ∧ 0 ≤ (number T (D (o.star J))).re

/-- **Step 2.** If the number is zero, the square of the norms grows like the radius `R`, and a shift of the cutoff by `a` changes it by `|a|²/R`. -/
def NormNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T → ∀ (J : V) (D : V →ₗ[ℂ] V), o.par J = -J → Commutes o T J D →
    number T (D (o.star J)) = 0 → ∀ Ω : T.domain, (Ω:T.H) = T.vacuum →
      ∀ t : ℝ → ℝ, ContDiff ℝ ∞ t → HasCompactSupport t → ∫ s, t s = 1 → ∀ b : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
        ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ a : Fin 3 → ℝ, ‖a‖ ≤ R → ∀ h h' : Test, (∀ x, h x = t (x 3) * b fun i => x i.castSucc / R) →
          (∀ x, h' x = t (x 3) * b fun i => (x i.castSucc - a i) / R) →
          size o T Ω J h ≤ C * R ∧ size o T Ω J (h' - h) ≤ C * ‖a‖ ^ 2 / R

/-- The number of the adjoint current is the complex conjugate. -/
def AdjointNumberNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → ∀ (J : V) (D : V →ₗ[ℂ] V), o.par J = -J → Commutes o T J D →
    number T (o.adjointVariation D (o.star (o.star J))) = conj (number T (D (o.star J)))

/-! ## Means of odd words -/

/-- The point `(a₀,a₁,a₂,0)`. -/
def inSpace (a : Fin 3 → ℝ) : Space := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) a 0)

/-- The word with labels `v` and test functions `f`, translated by `a`. -/
def moved {k : ℕ} (v : Fin k → V) (f : Fin k → Test) (a : Space) : Word V := List.ofFn fun i => (v i, SchwartzMap.compSubConstCLM ℂ a (f i))

/-- The mean of the translates of a word over the points of a cubic lattice. -/
def meanWord (T : Theory V) (Ω : T.domain) {k : ℕ} (v : Fin k → V) (f : Fin k → Test) (n : ℕ) : T.domain :=
  ((n:ℂ) ^ 3)⁻¹ • ∑ a : Fin 3 → Fin n, T.word (moved v f (inSpace fun i => (a i : ℝ))) Ω

/-- **Step 3.** The constants do not depend on the test functions. All supports lie in the ball of radius `ρ`. -/
def MeanOddNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T → ∀ (k : ℕ) (v : Fin k → V) (e : Fin k → ℂ),
    (∀ i, (e i = 1 ∨ e i = -1) ∧ o.par (v i) = e i • v i) → ∏ i, e i = -1 → ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ Ω : T.domain, (Ω:T.H) = T.vacuum →
      ∀ ρ : ℝ, 1 ≤ ρ → ∀ f : Fin k → Test, (∀ i, ∀ x ∈ tsupport (f i), ‖x‖ ≤ ρ) → ∀ n : ℕ, 1 ≤ n →
        ‖(meanWord T Ω v f n : T.H)‖ ^ 2 ≤ C * (ρ / n) ^ 3 * ∏ i, (s.sup (schwartzSeminormFamily ℂ Space ℂ) (f i)) ^ 2

/-! ## Results -/

/-- **Step 4.** -/
def VanishesNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T → ∀ (J : V) (D : V →ₗ[ℂ] V), o.par J = -J →
    (∀ v f, T.field (o.par (D v)) f = -T.field (D (o.par v)) f) → Commutes o T J D → number T (D (o.star J)) = 0 → Ward.Vanishes o T D

/-- From real time back to Euclidean points. -/
def BackNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), Euclidean o G → ∀ T : Theory V, Wightman o T → Continues T G → ∀ D : V →ₗ[ℂ] V,
    (∀ v, IsNull G (o.par (D v) + D (o.par v))) → Ward.Vanishes o T D → ∀ k (u : Fin k → V) y, Function.Injective y → ∑ i, G k y (hit o D i u) = 0

/-- **Step 5.** -/
def InsideNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T → ∀ (J : V) (D : V →ₗ[ℂ] V), Commutes o T J D →
    ∀ M : Submodule ℂ V, J ∈ M → (∀ v ∈ M, o.par v ∈ M) → ∀ Ω : T.domain, (Ω:T.H) = T.vacuum → ∀ w : List (V × Test), (∀ e ∈ w, e.1 ∈ M) → ∀ s > 0,
      ∃ χ ∈ T.words (M : Set V), ‖(T.vary o D w Ω : T.H) - χ‖ < s

/-- **Step 6.** For all labels. -/
def ChargeNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T → ∀ (J : V) (D : V →ₗ[ℂ] V), o.par J = -J → Commutes o T J D →
    number T (D (o.star J)) = 0 → ∀ h, IsChargeSequence h → ∀ Ω : T.domain, (Ω:T.H) = T.vacuum → ∀ ψ ∈ T.words Set.univ, ∀ w : List (V × Test),
      Tendsto (fun R => ⟪(ψ:T.H), T.field J (h R) (T.word w Ω)⟫_ℂ) atTop (𝓝 ⟪(ψ:T.H), T.vary o D w Ω⟫_ℂ)

end
end TargetReconstruction.Flux
