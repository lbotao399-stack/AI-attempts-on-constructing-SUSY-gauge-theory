import LatticeGap.Fields
import GoT.Defs

/-!
# The limit of the lattice theory

`Trajectory` fixes the lattices and couplings, `Renormalization` the lattice fields.
`IsLatticeLimit` says that all their correlation functions converge to those of a family of
theories `T λ`, averaged over `λ`. Each `T λ` is meant to be one pure vacuum.
-/

noncomputable section

open scoped BigOperators ContDiff InnerProductSpace Topology
open MeasureTheory Filter Complex GoT
open XuGap.ActualFiniteSU2OverlapU01

namespace LatticeGap

/-! ## Lattices and couplings -/

/-- Finite lattices with cutoff `N` and period `i`. The cutoff is common to all periods.
[OA Antiperiodic common trajectory §1 (1); OA Schedule limits §1] -/
structure Trajectory where
  /-- Lattice spacing in the fixed physical unit. -/
  a : ℕ → ℝ
  a_pos : ∀ N, 0 < a N
  a_lim : Tendsto a atTop (𝓝 0)
  /-- Physical side of the four-torus. -/
  side : ℕ → ℝ
  side_lim : Tendsto side atTop atTop
  lattice : ℕ → ℕ → Geometry
  lattice_side : ∀ i N, ((lattice i N).n : ℝ) * a N = side i
  /-- Bare inverse coupling `4/g²`, one number for each finite lattice. -/
  β : ℕ → ℕ → ℝ
  β_nonneg : ∀ i N, 0 ≤ β i N
  /-- Asymptotic freedom with the one-loop slope of N = 1 SU(2).
  [OA Occupied running, after (4)] -/
  β_run : ∀ i, Tendsto (fun N => β i N / Real.log (1 / a N)) atTop (𝓝 (3 / Real.pi ^ 2))
  /-- Residual gluino mass in lattice units. Zero is allowed. -/
  m : ℕ → ℕ → ℝ
  m_nonneg : ∀ i N, 0 ≤ m i N
  /-- The gluino mass in physical units tends to zero, also after any power of the coupling.
  [OA Schedule limits §1 has `m = 0`; D01 common residual trajectory has `m > 0`] -/
  m_lim : ∀ i (K : ℕ), Tendsto (fun N => m i N / a N * β i N ^ K) atTop (𝓝 0)

namespace Trajectory

variable (tr : Trajectory)

/-- The number of sites on an edge. -/
abbrev size (i N : ℕ) : ℕ := (tr.lattice i N).n

/-- The physical position of a site. Axis 3 of the lattice is Euclidean time, coordinate 0 here.
The origin is a site in the middle, and the antiperiodic seam is at the edge. -/
def pos (i N : ℕ) (x : Site (tr.size i N)) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    tr.a N * ((coord x (μ - 1)).val - (tr.size i N : ℝ) / 2)

end Trajectory

/-! ## Renormalized lattice fields -/

/-- For each finite lattice a linear map from labels to lattice polynomials. The value at the list
`γ` is the part that is smeared with `∂^γ f`. This includes the renormalization constants and the
mixing with fields of lower or equal dimension. The map depends on the lattice and on nothing else:
not on the other fields of a product, not on the test functions, not on the gauge field.
[OA Schedule products (1), (3); OA Schedule columns (6)-(8); OA Schedule limits §1] -/
structure Renormalization (tr : Trajectory) where
  ren : ℕ → ℕ → Label →ₗ[ℂ] (List (Fin 4) →₀ Raw)
  /-- A field of dimension `n/2` uses gauge invariant polynomials of at most this dimension. -/
  ren_dim : ∀ i N n, ∀ V ∈ Label.dim n, ∀ γ, ren i N V γ ∈ polyDim (n - 2 * γ.length)
  /-- Dimensions are canonical up to factors smaller than every power of the cutoff. The constant
  does not depend on the period. -/
  ren_bound : ∀ n, ∀ V ∈ Label.dim n, ∀ γ l, ∀ ε > 0, ∃ C, ∀ i N,
    ‖coeff l (ren i N V γ)‖ ≤
      C * tr.a N ^ (-ε - ((n : ℝ) - 2 * γ.length - wordWeight l) / 2)

/-- `∂^γ f` for lattice directions `γ`. -/
def profile (γ : List (Fin 4)) (f : Test) : Test :=
  γ.foldr (fun μ h => LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single (μ + 1) (1 : ℝ)) h) f

namespace Renormalization

variable {tr : Trajectory} (R : Renormalization tr)

/-- `Σ_x a⁴ Σ_γ ∂^γ f(x) [ren V]_γ(x)` on a link configuration. -/
def smear (i N : ℕ) (V : Label) (f : Test) (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  ∑ x, (tr.a N ^ 4 : ℂ) • (R.ren i N V).sum fun γ P =>
    profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P

/-- The renormalized field with its own mean value subtracted. -/
def field (i N : ℕ) (V : Label) (f : Test) (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  R.smear i N V f U - algebraMap ℂ _ (expect (tr.β i N) (tr.m i N) (R.smear i N V f))

/-- The correlation function of `k` renormalized fields on one finite lattice. -/
def corr (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) : ℂ :=
  expect (tr.β i N) (tr.m i N) fun U => (List.ofFn fun j => R.field i N (V j) (f j) U).prod

end Renormalization

/-! ## Correlation functions of a continuum theory at Euclidean points -/

/-- `Im (z_{j+1} - z_j)` lies in the open forward cone. -/
def tube (k : ℕ) : Set (Fin k → Fin 4 → ℂ) :=
  {z | ∀ i j : Fin k, i.val + 1 = j.val → 0 < (z j 0 - z i 0).im ∧
    ∑ s : Fin 3, (z j s.succ - z i s.succ).im ^ 2 < (z j 0 - z i 0).im ^ 2}

/-- `F` is holomorphic in the tube and its boundary value is `⟨Ω, φ_{V₁}(x₁) ⋯ φ_{V_k}(x_k) Ω⟩`.
There is at most one such `F` on the tube. -/
def Continues (T : Theory) {k : ℕ} (V : Fin k → T.L) (F : (Fin k → Fin 4 → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ F (tube k) ∧ ∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) →
    Tendsto (fun ε : ℝ => ∫ x : Fin k → E4,
        F (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) * ∏ j, h j (x j))
      (𝓝[>] 0)
      (𝓝 ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (V j) (h j)).prod T.Ω : T.H)⟫_ℂ)

/-- The point `t = i x₄` over a Euclidean point. -/
def euclid {k : ℕ} (x : Fin k → E4) : Fin k → Fin 4 → ℂ :=
  fun j μ => if μ = 0 then (x j 0 : ℂ) * I else (x j μ : ℂ)

/-- Compact supports, one after the other in Euclidean time. -/
def TimeOrdered {k : ℕ} (f : Fin k → Test) : Prop :=
  (∀ j, HasCompactSupport (f j)) ∧
    ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x 0 < y 0

/-- A probability space of continuum theories. In each of them every label has a field. -/
structure Vacua where
  Λ : Type
  [meas : MeasurableSpace Λ]
  μ : Measure Λ
  prob : IsProbabilityMeasure μ
  T : Λ → Theory
  read : ∀ l, Label →ₗ[ℂ] (T l).L
  /-- The correlation functions in the tube. -/
  W : Λ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ

attribute [instance] Vacua.meas

/-- The smeared Euclidean correlation function of one theory of the family. -/
def Vacua.corr (v : Vacua) (l : v.Λ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) : ℂ :=
  ∫ x : Fin k → E4, v.W l k V (euclid x) * ∏ j, f j (x j)

/-- The family `v` is the limit of the lattice theory. First the cutoff is removed at each fixed
physical period, then the period goes to infinity.
[OA Schedule limits §1; OA Schedule sectors, Theorems 3 and 5] -/
structure IsLatticeLimit {tr : Trajectory} (R : Renormalization tr) (v : Vacua) : Prop where
  /-- Correlation functions of all lists of fields, of all dimensions, converge to the average
  of those of the theories `T λ`. For given test functions the periods that are too small to contain
  their supports do not matter. -/
  converges : ∃ box : ℕ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Test) → ℂ,
    ∀ (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), TimeOrdered f →
      (∀ᶠ i in atTop, Tendsto (fun N => R.corr i N V f) atTop (𝓝 (box i k V f))) ∧
      Integrable (fun l => v.corr l V f) v.μ ∧
      Tendsto (fun i => box i k V f) atTop (𝓝 (∫ l, v.corr l V f ∂v.μ))
  /-- They are the correlation functions of the operators `T.field` on `T.H`. -/
  continues : ∀ᵐ l ∂v.μ, ∀ (k : ℕ) (V : Fin k → Label),
    Continues (v.T l) (fun j => v.read l (V j)) (v.W l k V)
  /-- `T` has no other fields. -/
  onto : ∀ᵐ l ∂v.μ, Function.Surjective (v.read l)
  dim : ∀ᵐ l ∂v.μ, ∀ n, (v.T l).dim n = (Label.dim n).map (v.read l)
  /-- The adjoint of a field is the same label in all vacua. So the average is again an expectation
  value, with `∫ ⟨A* A⟩ ≥ 0`. Without this clause the averages could cancel: phases `read l = c l • r`
  would connect lattice fields that are zero with any theory.
  [OA Schedule sectors, Theorem 3: one map `V ↦ φ_V`, one `θ`] -/
  star : ∃ σ : Label → Label, ∀ᵐ l ∂v.μ, ∀ V, (v.T l).star (v.read l V) = v.read l (σ V)
  /-- Each field obeys one energy bound in all vacua. So the vacuum expectation values of a field are
  bounded functions of the vacuum, and their mixed moments determine their distribution. The complex
  conjugates are covered by `star`. Without this clause
  two different families of vacua can have the same averages.
  [OA Schedule sectors, Theorem 3 (a): (5) with the same constants] -/
  bounded : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ᵐ l ∂v.μ, ∀ (h : Test) w,
    ‖((v.T l).U.energy k ((v.T l).field (v.read l V) h w) : (v.T l).H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖((v.T l).U.energy (k + N) w : (v.T l).H)‖
  /-- No field is lost: up to each dimension at most as many labels have the field zero as in the
  free theory, where these are the field equations. Only the **dimension** of `freeNull` is used, not
  which labels are in it.
  [OA Schedule field equations, Theorem 1; OA Schedule sectors, Theorem 5] -/
  null : ∀ᵐ l ∂v.μ, ∀ n, Module.finrank ℂ ↥(LinearMap.ker (v.read l) ⊓ Label.dim n) ≤
    Module.finrank ℂ ↥(freeNull ⊓ Label.dim n)

end LatticeGap
