import Recon.Stmt.Lorentz

/-! # `LorentzFixed`: statements

A vector that the translations fix is also fixed by the Lorentz group. Let `u` be such a vector. In a word of fields on the vacuum whose supports are ordered to
the right (each later one in the right wedge of each earlier one) the boost along the third axis can be continued to complex parameters `s + iθ`, `0 ≤ θ ≤ π`
(`StripWord`, `StripTurned`). At `θ = π` the supports are ordered to the left, and locality reverses the order of the fields (`ReverseOrder`), so a second strip
begins there. The two strips give a bounded function with a period in `θ`, and it does not depend on `s` (`StripFacts`). These words are enough to separate the fixed
vectors (`WedgeTotal`), so the boosts fix `u`, and then the whole group does (`BoostNormal`).
The third axis is enough, so the two matrices of a boost agree, also at complex parameters.
Source: this argument is ours, not in the notes; it replaces the Euclidean rotations by the complex boosts.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon.Fixed

/-- `φ(h₀) ⋯ φ(h_{n-1}) Ω`. -/
def wd (T : Theory) {n : ℕ} (V : Fin n → T.L) (h : Fin n → Test) : T.U.smooth := (List.ofFn fun j => T.field (V j) (h j)).prod T.Ω

def re4 {n : ℕ} (x : Fin n → E4) : Fin n → Fin 4 → ℂ := fun j μ => (x j μ : ℂ)

def lift {n : ℕ} (ε : ℝ) (z : Fin n → Fin 4 → ℂ) : Fin n → Fin 4 → ℂ := fun j μ => z j μ + if μ = 0 then (ε * j.val : ℝ) * I else 0

def Inv (T : Theory) : Set T.H := {u | ∀ x, T.U.trans x u = u}

def cl : Set ℂ := {t | 0 ≤ t.im ∧ t.im ≤ Real.pi}

def op : Set ℂ := {t | 0 < t.im ∧ t.im < Real.pi}

def edge : Set ℂ := {t | t.im = 0 ∨ t.im = Real.pi}

/-- The boost along the third axis, `diag (e^{t/2}, e^{-t/2})`, for complex `t`. -/
def bz (t : ℂ) : SL2 := ⟨!![cexp (t / 2), 0; 0, cexp (-(t / 2))], by simp [Matrix.det_fin_two_of, ← Complex.exp_add]⟩

/-- Compact supports, each later one in the right wedge of each earlier one. -/
def Wedge {n : ℕ} (h : Fin n → Test) : Prop := (∀ j, HasCompactSupport (h j)) ∧
  ∀ i j, i < j → ∀ x ∈ tsupport (h i), ∀ y ∈ tsupport (h j), |y 0 - x 0| < y 3 - x 3

/-- `h'` is `h` moved by the (real) matrix of the boost `t`, for `t` on the edge of the strip. -/
def Carried {n : ℕ} (t : ℂ) (h h' : Fin n → Test) : Prop :=
  ∀ x y : Fin n → E4, re4 y = cboost 2 t (re4 x) → ∀ j, h' j (y j) = h j (x j)

/-- 1. Analysis only. -/
def ParamFamily : Prop :=
  ∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure] (X : Type) [MetricSpace X] (S : Set X)
    (B : V → ℂ) (h : W → ℂ) (m : X → W →L[ℝ] V →L[ℝ] ℂ) (c : X → V →L[ℝ] ℂ),
    B.HasTemperateGrowth → ContDiff ℝ ∞ h → HasCompactSupport h → ContinuousOn m S → ContinuousOn c S →
    (∀ x ∈ S, ∀ p, (∀ d, m x d p = 0) → p = 0) →
    (∀ x₀ ∈ S, ∃ C : ℝ, ∀ᶠ x in 𝓝[S] x₀, ∀ d ∈ tsupport h, ∀ p, B p ≠ 0 → (m x d p + c x p).re ≤ C) →
    ∃ K : X → 𝓢(V, ℂ), ContinuousOn K S ∧ ∀ x ∈ S, ∀ p, K x p = B p * ∫ d, h d * cexp (m x d p + c x p) ∂μ

/-- 2. `Kernels` and their averages over boosted wedge points, up to the edges of the strip. No theory. -/
def WedgeKernels : Prop :=
  ∃ β : E4 → ℂ, (∀ p ∈ forwardCone, β p = 1) ∧ ∃ κ : ℝ → Test, (∀ ε > 0, ∀ p, PoincareRep.symbol (κ ε) p = β p * cexp (-(ε * p 0 : ℝ))) ∧
    ∃ ρ : Test, ∫ x, ρ x = 1 ∧ ∀ n : ℕ, ∃ R : (Fin (n + 1) → Fin 4 → ℂ) → 𝓢(Fin (n + 1) → E4, ℂ),
      ContinuousOn R (tube (n + 1)) ∧ (∀ w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => w (R z)) (tube (n + 1))) ∧
      (∀ ε > 0, ∀ x y : Fin (n + 1) → E4, R (lift ε (re4 x)) y =
        ρ (y 0) * ∏ j : Fin n, κ ε ((y j.succ - x j.succ) - (y j.castSucc - x j.castSucc))) ∧
      ∀ h : Fin (n + 1) → Test, Wedge h → ∃ K : ℂ × ℝ → 𝓢(Fin (n + 1) → E4, ℂ), ContinuousOn K (cl ×ˢ Icc 0 1) ∧
        (∀ w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ, DifferentiableOn ℂ (fun t => w (K (t, 0))) op) ∧
        ∀ t ∈ cl, ∀ ε ∈ Icc (0 : ℝ) 1, (t ∈ op ∨ 0 < ε) → ∀ w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ,
          w (K (t, ε)) = ∫ x : Fin (n + 1) → E4, (∏ j, h j (x j)) * w (R (lift ε (cboost 2 t (re4 x))))

/-- 3. One word with fixed labels. The invariant vector `u` stands on the left only, `q` does not depend on it. -/
def StripWord : Prop :=
  ∀ T, Core T → ∀ n (V : Fin n → T.L), ∃ W : T.H → (Fin n → Fin 4 → ℂ) → ℂ,
    (∀ u ∈ Inv T, DifferentiableOn ℂ (W u) (tube n) ∧ ∀ h : Fin n → Test, (∀ j, HasCompactSupport (h j)) →
      Tendsto (fun ε : ℝ => ∫ x : Fin n → E4, W u (lift ε (re4 x)) * ∏ j, h j (x j)) (𝓝[>] 0) (𝓝 ⟪u, (wd T V h : T.H)⟫_ℂ)) ∧
    ∀ h, Wedge h → ∃ q : ℂ → T.H, ContinuousOn q cl ∧ ∀ u ∈ Inv T, DifferentiableOn ℂ (fun t => ⟪u, q t⟫_ℂ) op ∧
      (∀ t ∈ op, ⟪u, q t⟫_ℂ = ∫ x : Fin n → E4, (∏ j, h j (x j)) * W u (cboost 2 t (re4 x))) ∧
      ∀ t ∈ edge, ∀ h', Carried t h h' → ⟪u, q t⟫_ℂ = ⟪u, (wd T V h' : T.H)⟫_ℂ

/-- 4. Complex analysis: (a) zero on one edge, (b) two strips that fit together. -/
def StripFacts : Prop :=
  (∀ g : ℂ → ℂ, ContinuousOn g cl → DifferentiableOn ℂ g op → (∀ s : ℝ, g s = 0) → ∀ t ∈ cl, g t = 0) ∧
  ∀ (g g' : ℂ → ℂ) (a b : ℂ), ContinuousOn g cl → ContinuousOn g' cl → DifferentiableOn ℂ g op → DifferentiableOn ℂ g' op →
    (∃ C, ∀ t ∈ cl, ‖g t‖ ≤ C ∧ ‖g' t‖ ≤ C) → a ^ 2 = 1 → b ^ 2 = 1 →
    (∀ s : ℝ, g' s = a * g (s + Real.pi * I)) → (∀ s : ℝ, g' (s + Real.pi * I) = b * g s) → ∀ s : ℝ, g s = g 0

/-- 5. The word with turned labels, bounded on the closed strip. -/
def StripTurned : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → Fields T → Relativity T → ∀ n (V : Fin n → T.L) h, Wedge h → ∀ u ∈ Inv T,
    ∃ g : ℂ → ℂ, ContinuousOn g cl ∧ DifferentiableOn ℂ g op ∧ (∃ C, ∀ t ∈ cl, ‖g t‖ ≤ C) ∧
      ∀ t ∈ edge, ∀ h', Carried t h h' → g t = ⟪u, (wd T (fun j => T.rot (bz t, bz t) (V j)) h' : T.H)⟫_ℂ

/-- 6. The order of fields at spacelike distance can be reversed. The sign depends on the parities only. -/
def ReverseOrder : Prop :=
  ∀ n (s : Fin n → ℂ), (∀ j, s j = 1 ∨ s j = -1) → ∃ a : ℂ, a ^ 2 = 1 ∧ ∀ T, Locality T → ∀ (V : Fin n → T.L) (h : Fin n → Test),
    (∀ j, T.par (V j) = s j • V j) → (∀ i j, i < j → Spacelike (h i) (h j)) → wd T V h = a • wd T (V ∘ Fin.rev) (h ∘ Fin.rev)

/-- 7. Words with wedge ordered supports are total on the invariant vectors. -/
def WedgeTotal : Prop :=
  ∀ T, Fields T → T.U.SpectrumIn forwardCone → ∀ u ∈ Inv T,
    (∀ n (V : Fin n → T.L) h, Wedge h → ⟪u, (wd T V h : T.H)⟫_ℂ = 0) → u = 0

/-- 8. Group. -/
def BoostNormal : Prop := ∀ N : Subgroup SL2, N.Normal → (∀ t : ℝ, bz t ∈ N) → N = ⊤

end Recon.Fixed
