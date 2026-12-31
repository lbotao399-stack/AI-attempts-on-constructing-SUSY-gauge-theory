import TargetReconstruction.Rotation.Nodes

/-!
# The estimates of `RotationFromStress`: statements

The rest of the proof is a rate for two functions at large distance `r`: the two-point function `K` of the stress tensor (`r⁻⁶`, `StressRate`) and the function `F` of a projected word (`r⁻⁴ log r`, `WordRate`).
`TailSplit` puts them together by the Cauchy-Schwarz inequality.

For `K`: it is a polynomial of bounded degree on each sphere (`PairFinite`). Its values at the complex points `r (cosh η e₃ + i sinh η e)` have the distance `r e^(-η)` from the singularity, so the parts of degree at least
four are `O(r⁻⁴)`, and `O(r⁻⁶)` once `K` itself decays. The parts of lower degree are zero up to these errors, by the conservation law and the right angles (`QuadStep`).
-/

namespace TargetReconstruction.Rotation
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The unit vector of the axis `μ`. -/
abbrev axis (μ : Fin 4) : Space := EuclideanSpace.single μ 1

/-! ## Cones, measures, point words -/

/-- The closed cone about the axis `μ`. -/
def ConeAt (μ : Fin 4) : Set Space := {q | 0 ≤ q μ ∧ ∑ ν ∈ Finset.univ.erase μ, q ν ^ 2 ≤ q μ ^ 2}

/-- `exp(-t q_μ + i ∑ x_ν q_ν)`, with the sum over the axes other than `μ`. -/
def weight (μ : Fin 4) (t : ℝ) (x q : Space) : ℂ := cexp (-(t * q μ : ℝ) + I * (∑ ν ∈ Finset.univ.erase μ, x ν * q ν : ℝ))

/-- Fields at points. -/
abbrev Dots (V : Type) := List (V × Space)

def dots (G : Points V) (w : Dots V) : ℂ := G w.length (fun j => (w.get j).2) fun j => (w.get j).1

/-- The reflected word, as `Reflected`. -/
def mirrored (o : Ops V) (w : Dots V) : Dots V := (w.map fun e => (o.star e.1, flip e.2)).reverse

def pushed (a : Space) (w : Dots V) : Dots V := w.map fun e => (e.1, e.2 + a)

/-- Negative times that decrease from left to right, as `Past`. -/
def Below (w : Dots V) : Prop := w.Pairwise (fun e e' => e'.2 3 < e.2 3) ∧ ∀ e ∈ w, e.2 3 < 0

/-- As `form`. -/
def dotForm (o : Ops V) (G : Points V) {n : ℕ} (c : Fin n → ℂ) (w w' : Fin n → Dots V) : ℂ :=
  ∑ i, ∑ j, conj (c i) * c j * dots G (mirrored o (w i) ++ w' j)

/-- **A1, closed.** A bounded positive function on the half space of translations is the transform of a measure, on the cone if the Laplace operator is positive too. -/
def ConeMeasure : Prop :=
  ∀ f : Space → ℂ, ContinuousOn f {a | 0 ≤ a 3} → ContDiffOn ℝ ∞ f {a | 0 < a 3} → (∃ C, ∀ a, 0 ≤ a 3 → ‖f a‖ ≤ C) →
    (∀ a, 0 ≤ a 3 → f (-flip a) = conj (f a)) →
    (∀ n (c : Fin n → ℂ) (a : Fin n → Space), (∀ i, 0 ≤ a i 3) → 0 ≤ (∑ i, ∑ j, conj (c i) * c j * f (a j - flip (a i))).re) →
    (∀ n (c : Fin n → ℂ) (a : Fin n → Space), (∀ i, 0 < a i 3) →
      0 ≤ (∑ i, ∑ j, conj (c i) * c j * ∑ μ, iteratedDeriv 2 (fun t : ℝ => f (a j - flip (a i) + t • axis μ)) 0).re) →
    ∃ m : Measure Space, IsFiniteMeasure m ∧ m (ConeAt 3)ᶜ = 0 ∧ ∀ a, 0 ≤ a 3 → f a = ∫ q, weight 3 (a 3) a q ∂m

/-- **A1.** The translations of a combination of point words in the past. -/
def PointSpectral : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), RightAngles o G → EuclideanCone o G →
    ∀ n (c : Fin n → ℂ) (w : Fin n → Dots V), (∀ i, Below (w i)) →
      ∃ m : Measure Space, IsFiniteMeasure m ∧ m (ConeAt 3)ᶜ = 0 ∧
        ∀ a, 0 ≤ a 3 → dotForm o G c w (fun i => pushed (flip a) (w i)) = ∫ q, weight 3 (a 3) a q ∂m

/-- **A2.** The two-point functions grow at most like a power at short distance. -/
def PairGrowth : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), RightAngles o G → EuclideanCone o G →
    ∀ v, ∃ (M : ℕ) (C : ℝ), ∀ t, 0 < t → t ≤ 1 → ‖G 2 ![t • axis 3, 0] ![o.star v, v]‖ ≤ C / t^M

/-! ## The two-point function of the stress tensor -/

/-- The rotation by `π/2` in the plane `a b`. -/
def quarterTurn (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := fun μ ν =>
  if ν = a then (if μ = b then 1 else 0) else if ν = b then (if μ = a then -1 else 0) else if μ = ν then 1 else 0

/-- The point `R x`. -/
def moved (R : Matrix (Fin 4) (Fin 4) ℝ) (x : Space) : Space := WithLp.toLp 2 (R *ᵥ x.ofLp)

/-- The sign of the reflected component `μ ν`, as in `StressLaws.star`. -/
def tensorSign (μ ν : Fin 4) : ℂ := (if μ = 3 then -1 else 1) * (if ν = 3 then -1 else 1)

/-- What the two-point function `⟨T_{μν}(x) T_{κl}(0)⟩` satisfies after its limit at infinity is subtracted. -/
structure StressPair (K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Space → ℂ) : Prop where
  smooth : ∀ μ ν κ l, ContDiffOn ℝ ∞ (K μ ν κ l) {x | x ≠ 0}
  symm : ∀ μ ν κ l x, x ≠ 0 → K μ ν κ l x = K ν μ κ l x
  symm' : ∀ μ ν κ l x, x ≠ 0 → K μ ν κ l x = K μ ν l κ x
  exchange : ∀ μ ν κ l x, x ≠ 0 → K μ ν κ l x = K κ l μ ν (-x)
  conserved : ∀ ν κ l x, x ≠ 0 → ∑ μ, deriv (fun t : ℝ => K μ ν κ l (x + t • axis μ)) 0 = 0
  turn : ∀ a b, a ≠ b → ∀ μ ν κ l x, x ≠ 0 → K μ ν κ l x =
    ∑ μ', ∑ ν', ∑ κ', ∑ l', ((quarterTurn a b μ' μ * quarterTurn a b ν' ν * quarterTurn a b κ' κ * quarterTurn a b l' l : ℝ) : ℂ) * K μ' ν' κ' l' (moved (quarterTurn a b) x)
  spectral : ∀ (c : Fin 4 → Fin 4 → ℂ) (s : ℝ), 0 < s → ∃ m : Measure Space, IsFiniteMeasure m ∧ m (ConeAt 3)ᶜ = 0 ∧
    ∀ x : Space, s ≤ x 3 → ∑ μ, ∑ ν, ∑ κ, ∑ l, conj (c μ ν) * c κ l * tensorSign μ ν * K μ ν κ l x = ∫ q, weight 3 (x 3 - s) x q ∂m
  growth : ∀ μ ν, ∃ (M : ℕ) (C : ℝ), ∀ t, 0 < t → t ≤ 1 → ‖K μ ν μ ν (t • axis 3)‖ ≤ C / t^M
  vanish : ∀ μ ν κ l, Tendsto (fun r : ℝ => K μ ν κ l (r • axis 3)) atTop (𝓝 0)

/-- **A3.** The stress tensor gives such a function. -/
def StressIsPair : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    RightAngles o G → EuclideanCone o G → StressLaws o G T S n →
      ∃ c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ, StressPair fun μ ν κ l x => G 2 ![x, 0] ![T μ ν, T κ l] - c μ ν κ l

/-! ## The rate of the stress tensor -/

/-- `∑ c_n e^{inθ}` with `|n| ≤ N`. -/
def Trigonometric (N : ℕ) (f : ℝ → ℂ) : Prop := ∃ c : ℤ → ℂ, ∀ θ : ℝ, f θ = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * cexp (I * n * θ)

/-- **E1, closed.** A periodic function that continues from each of four arcs to a strip, with exponential growth, is a trigonometric polynomial. -/
def CircleFinite : Prop :=
  ∀ (f : ℝ → ℂ) (M : ℕ), (∀ θ, f (θ + 2 * Real.pi) = f θ) →
    (∀ k : Fin 4, ∃ (F : ℂ → ℂ) (C : ℝ), DifferentiableOn ℂ F {z | |z.re - k * (Real.pi / 2)| < 1} ∧ (∀ θ : ℝ, |θ - k * (Real.pi / 2)| < 1 → F θ = f θ) ∧
      ∀ z : ℂ, |z.re - k * (Real.pi / 2)| < 1 → ‖F z‖ ≤ C * Real.exp (M * |z.im|)) → Trigonometric M f

/-- The polynomial `P` at a complex point. -/
def at' (P : MvPolynomial (Fin 4) ℂ) (z : Fin 4 → ℂ) : ℂ := MvPolynomial.eval z P

/-- **E2, closed.** A function on the unit sphere with bounded frequencies on all circles parallel to the coordinate planes is a polynomial. -/
def FiniteHarmonics : Prop :=
  ∀ N : ℕ, ∃ D : ℕ, ∀ f : Space → ℂ, ContinuousOn f (Metric.sphere 0 1) →
    (∀ i j, i ≠ j → ∀ x : Space, ‖x‖ = 1 → Trigonometric N fun θ => f (moved (planar i j θ) x)) →
    ∃ P : MvPolynomial (Fin 4) ℂ, P.totalDegree ≤ D ∧ ∀ x : Space, ‖x‖ = 1 → f x = at' P fun i => x i

def FiniteOnSpheres (K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Space → ℂ) : Prop :=
  ∃ D : ℕ, ∀ μ ν κ l r, 0 < r → ∃ P : MvPolynomial (Fin 4) ℂ, P.totalDegree ≤ D ∧ ∀ x : Space, ‖x‖ = r → K μ ν κ l x = at' P fun i => x i

/-- **E3.** From `growth`, `spectral` and the right angles. -/
def PairFinite : Prop := ∀ K, StressPair K → FiniteOnSpheres K

/-- The complex point `cosh η e₃ + i sinh η e` of the unit sphere. -/
def tubePoint (η : ℝ) (e : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℂ := Fin.snoc (fun j => I * (Real.sinh η * e j : ℝ)) (Real.cosh η : ℂ)

/-- **E4, closed.** A polynomial that is bounded at the points `tubePoint η e` with `e^η` near `r` has parts of degree at least four of size `r⁻⁴`. -/
def PolynomialBound : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, ∀ P : MvPolynomial (Fin 4) ℂ, P.totalDegree ≤ D → ∀ r B : ℝ, 2 ≤ r → 0 ≤ B →
    (∀ η, r / 2 ≤ Real.exp η → Real.exp η ≤ r → ∀ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 → ‖at' P (tubePoint η e)‖ ≤ B) →
      ∃ Q : MvPolynomial (Fin 4) ℂ, Q.totalDegree ≤ 3 ∧ ∀ x : Space, ‖x‖ = 1 → ‖at' P (fun i => x i) - at' Q fun i => x i‖ ≤ C * B / r^4

/-- `K` has degree at most three on the spheres, up to `O(r⁻q)`. -/
def Approx (K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Space → ℂ) (q : ℕ) : Prop :=
  ∃ C : ℝ, ∀ μ ν κ l r, 1 ≤ r → ∃ P : MvPolynomial (Fin 4) ℂ, P.totalDegree ≤ 3 ∧ ∀ x : Space, ‖x‖ = r → ‖K μ ν κ l x - at' P fun i => x i‖ ≤ C / r^q

/-- The rate on the axis. -/
def Decay (K : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Space → ℂ) (q : ℕ) : Prop := ∃ C : ℝ, ∀ μ ν r, 1 ≤ r → ‖K μ ν μ ν (r • axis 3)‖ ≤ C / r^q

/-- **E5.** All values at the points `r tubePoint η e` with `e^η ≤ r` are bounded. -/
def FirstApprox : Prop := ∀ K, StressPair K → FiniteOnSpheres K → Approx K 4

/-- **E6.** The mean over `e` has one more factor `1 / (r |p| sinh η)`, and the diagonal components are positive. -/
def SecondApprox : Prop := ∀ K, StressPair K → FiniteOnSpheres K → Decay K 4 → Approx K 6

/-- **E7.** The conservation law and the right angles leave nothing in degree zero and two. -/
def QuadStep : Prop := ∀ K, StressPair K → ∀ q, 1 ≤ q → Approx K q → Decay K q

/-- **E.** -/
def StressRate : Prop := ∀ K, StressPair K → Decay K 6

theorem stressRate_of (f : PairFinite) (a : FirstApprox) (b : SecondApprox) (s : QuadStep) : StressRate := fun K h =>
  s K h 6 (by norm_num) (b K h (f K h) (s K h 4 (by norm_num) (a K h (f K h))))

/-! ## The words -/

/-- For each axis and both directions `χ_μ F` is the transform of a measure on the cone about this axis. -/
structure ConeFunction (F : Space → ℂ) (χ : Fin 4 → ℝ) (R : ℝ) : Prop where
  pos : 0 < R
  sign : ∀ μ, χ μ = 1 ∨ χ μ = -1
  plus : ∃ μ, χ μ = 1
  minus : ∃ μ, χ μ = -1
  transform : ∀ μ (s : ℝ), s = 1 ∨ s = -1 → ∃ m : Measure Space, IsFiniteMeasure m ∧ m (ConeAt μ)ᶜ = 0 ∧
    ∀ x : Space, R ≤ s * x μ → χ μ * F x = ∫ q, weight μ (s * x μ - R) x q ∂m

/-- **B1.** The rate of such a function, from `SignRate`. -/
def WordRate : Prop := ∀ F χ R, ConeFunction F χ R → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ μ (r : ℝ), r₀ ≤ |r| → ‖F (r • axis μ)‖ ≤ C * (1 + Real.log |r|) / r^4

/-- The word `u` at `x`, moved by the element `q` of `Γ`. -/
def signed (o : Ops V) (q : (SL2 × SL2) × (Fin 4 → ℝ)) {k : ℕ} (x : Fin k → Space) (u : Fin k → V) : Dots V :=
  List.ofFn fun j => (o.rot q.1 (u j), WithLp.toLp 2 fun μ => q.2 μ * x j μ)

/-- The function of the translations that belongs to the projected word. -/
def wordPair (o : Ops V) (G : Points V) (Γ : Finset ((SL2 × SL2) × (Fin 4 → ℝ))) (ρ σ : Fin 4) {k : ℕ} (x : Fin k → Space) (u : Fin k → V) (a : Space) : ℂ :=
  ∑ q ∈ Γ, ∑ q' ∈ Γ, ((q.2 ρ * q.2 σ * (q'.2 ρ * q'.2 σ) : ℝ) : ℂ) * dots G (mirrored o (signed o q x u) ++ pushed a (signed o q' x u))

/-- No two points have a coordinate in common. -/
def Generic {k : ℕ} (x : Fin k → Space) : Prop := ∀ μ, Function.Injective fun i => x i μ

/-- **B2.** The reflections in the four axes differ by elements of `Γ`, so on a projected word they differ by the signs `χ`. -/
def WordCone : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), RightAngles o G → EuclideanCone o G →
    ∀ Γ, IsSigns Γ → ∀ ρ σ, ρ ≠ σ → ∀ k (x : Fin k → Space) (u : Fin k → V), Generic x → ∃ χ R, ConeFunction (wordPair o G Γ ρ σ x u) χ R

/-- **B3.** The Cauchy-Schwarz inequality between the stress tensor and the word, on both sides of a plane half way between them. -/
def TailSplit : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    RightAngles o G → EuclideanCone o G → StressLaws o G T S n →
    ∀ c' : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ, StressPair (fun μ ν κ l x => G 2 ![x, 0] ![T μ ν, T κ l] - c' μ ν κ l) →
    ∀ Γ, IsSigns Γ → ∀ ρ σ, ρ ≠ σ → ∀ k (x : Fin k → Space) (u : Fin k → V), Generic x →
      ∃ (c : Fin 4 → Fin 4 → ℂ) (C R : ℝ), 0 < R ∧ ∀ (p : Space) (κ : Fin 4), R ≤ |p κ| → ∀ μ ν,
        ‖projected o Γ ρ σ (fun y v => G (k+1) (Fin.cons p y) (Fin.cons (T μ ν) v)) x u - c μ ν‖^2 ≤
          C * (∑ α, ∑ β, ‖G 2 ![|p κ| • axis 3, 0] ![T α β, T α β] - c' α β α β‖) * ‖wordPair o G Γ ρ σ x u (-(p κ) • axis κ)‖

/-! ## The composition -/

/-- What the estimates have to give: beside a projected word at generic points the stress tensor tends to a constant, faster than the fourth power of the distance, in all directions. -/
def GenericDecay (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) : Prop :=
  ∀ Γ, IsSigns Γ → ∀ ρ σ, ρ ≠ σ → ∀ k (x : Fin k → Space) (u : Fin k → V), Generic x →
    ∃ c : Fin 4 → Fin 4 → ℂ, ∀ s > 0, ∃ r₀ > 0, ∀ (p : Space) (κ : Fin 4), r₀ ≤ |p κ| → ∀ μ ν,
      ‖projected o Γ ρ σ (fun y v => G (k+1) (Fin.cons p y) (Fin.cons (T μ ν) v)) x u - c μ ν‖ * |p κ|^4 ≤ s

/-- **F, for generic points.** The infinitesimal rotation is continuous in the points. -/
def InfinitesimalFromGeneric : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    RightAngles o G → StressLaws o G T S n → GenericDecay o G T →
      ∀ ρ σ, ρ ≠ σ → ∀ k (x : Fin k → Space) (u : Fin k → V), Function.Injective x → infinitesimal G S ρ σ x u = 0

end
end TargetReconstruction.Rotation
