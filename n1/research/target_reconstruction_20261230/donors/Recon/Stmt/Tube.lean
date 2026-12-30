import LatticeDag.FieldNodes
import LatticeDag.SectorNodes

/-! # Statements for the function in the tube

`SECTORS.md` §4.1 without the distribution in the difference variables. One family `R z` of Schwartz functions of `n + 1` points is holomorphic on
the tube. The function in the tube is `G z = ⟪Ω, Φ (R z)⟫`. Its boundary value and its integral over Euclidean points are values of the
same map `Φ` on integrals of the family. The spectrum is used in dimension four only, for the operator `β(H,P) e^{-εH}`.

Every `def … : Prop` in this file is a node. No node mentions `TubeFunction`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology FourierTransform

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- The part of `Fields` and `Relativity` that the function in the tube needs. No cyclic vacuum and no Lorentz group. -/
structure Core (T : Theory) : Prop where
  vacuum_norm : ‖(T.Ω : T.H)‖ = 1
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
  laws : FieldLaws T
  spectrum : T.U.SpectrumIn forwardCone

/-- Translation of a function of `m` points: `tr a P x = P (x - a)`. -/
abbrev tr {m : ℕ} (a : Fin m → E4) : 𝓢(Fin m → E4, ℂ) →L[ℂ] 𝓢(Fin m → E4, ℂ) := SchwartzMap.compSubConstCLM ℂ a

/-- `φ₀(h₀) s₀(U) φ₁(h₁) s₁(U) … φₙ(hₙ) Ω`, where `s(U) = ∫ s(x) U(x) dx`. -/
def chain (T : Theory) : ∀ n : ℕ, (Fin (n + 1) → T.L) → (Fin (n + 1) → Test) → (Fin n → Test) → T.U.smooth
  | 0, V, h, _ => T.field (V 0) (h 0) T.Ω
  | n + 1, V, h, s => T.field (V 0) (h 0) (Energy.act T.U (s 0) (chain T n (fun j => V j.succ) (fun j => h j.succ) fun j => s j.succ))

/-- The exponent `i Σ ⟨p_j, z_{j+1} - z_j⟩` with `⟨p, ζ⟩ = p⁰ ζ⁰ - p · ζ`. -/
def phase {n : ℕ} (z : Fin (n + 1) → Fin 4 → ℂ) (p : Fin n → E4) : ℂ :=
  I * ∑ j : Fin n, ((p j 0 : ℂ) * (z j.succ 0 - z j.castSucc 0) - ∑ s : Fin 3, (p j s.succ : ℂ) * (z j.succ s.succ - z j.castSucc s.succ))

/-! ## Schwartz functions, no theory -/

/-- A product of test functions is a test function of all points. -/
def ProductFunction : Prop :=
  ∀ (m : ℕ) (f : Fin m → Test), ∃ P : 𝓢(Fin m → E4, ℂ), ∀ x, P x = ∏ j, f j (x j)

/-- The integral of a continuous family with integrable seminorms is a Schwartz function and commutes with continuous linear maps. -/
def FamilyIntegral : Prop :=
  ∀ (m : ℕ) (G : (Fin m → E4) → 𝓢(Fin m → E4, ℂ)), Continuous G →
    (∀ k n : ℕ, Integrable fun a => SchwartzMap.seminorm ℂ k n (G a)) →
    ∃ F : 𝓢(Fin m → E4, ℂ), (∀ x, F x = ∫ a, G a x) ∧ ∀ w : 𝓢(Fin m → E4, ℂ) →L[ℂ] ℂ, ∫ a, w (G a) = w F

/-- Translations of all points: a continuous family, with integrable seminorms after multiplication by `P`. -/
def ShiftFamily : Prop :=
  ∀ (m : ℕ) (P Q : 𝓢(Fin m → E4, ℂ)), (Continuous fun x => tr x Q) ∧
    ∀ k n : ℕ, Integrable fun x => SchwartzMap.seminorm ℂ k n (P x • tr x Q)

/-- The convolution of `P` and `Q` is symmetric, tested with a distribution. -/
def Exchange : Prop :=
  ∀ (m : ℕ) (w : 𝓢(Fin m → E4, ℂ) →L[ℂ] ℂ) (P Q : 𝓢(Fin m → E4, ℂ)), ∫ x, P x * w (tr x Q) = ∫ x, Q x * w (tr x P)

/-- The exponents that decay on the support of `B`. -/
def Decaying {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V → ℂ) : Set (V →L[ℝ] ℂ) :=
  {l | ∃ c > 0, ∃ C : ℝ, ∀ p, B p ≠ 0 → c * ‖p‖ ≤ C - (l p).re}

/-- Near a decaying exponent `l₀`, `B g e^{l₀}` has Schwartz bounds for each `g` that grows slowly enough. With `g = e^h - 1`, `h`,
`e^h - 1 - h` this gives the continuity and the derivative of `l ↦ B e^l`. -/
def ExpFactor : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (B : V → ℂ), B.HasTemperateGrowth →
    ∀ l₀ ∈ Decaying B, ∃ r > 0, ∀ a k n : ℕ, ∃ M : ℝ, ∀ (g : V → ℂ) (K : ℝ), ContDiff ℝ ∞ g →
      (∀ i ≤ n, ∀ p, ‖iteratedFDeriv ℝ i g p‖ ≤ K * (1 + ‖p‖) ^ a * Real.exp (r * ‖p‖)) →
      ∀ p, ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun p => B p * g p * cexp (l₀ p)) p‖ ≤ M * K

/-- `l ↦ B e^l` is a holomorphic family of Schwartz functions on the decaying exponents. -/
def ExpFamily : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (B : V → ℂ), B.HasTemperateGrowth →
    ∃ E : (V →L[ℝ] ℂ) → 𝓢(V, ℂ), (∀ l ∈ Decaying B, ∀ p, E l p = B p * cexp (l p)) ∧ ContinuousOn E (Decaying B) ∧
      ∀ w : 𝓢(V, ℂ) →L[ℂ] ℂ, DifferentiableOn ℂ (fun l => w (E l)) (Decaying B)

/-- A smooth function of the momentum, one on the cone, that vanishes away from it. -/
def Cutoff : Prop :=
  ∃ β : E4 → ℂ, (∀ p ∈ forwardCone, β p = 1) ∧ (∀ n : ℕ, (fun p : Fin n → E4 => ∏ j, β (p j)).HasTemperateGrowth) ∧
    ∃ C : ℝ, ∀ p, β p ≠ 0 → √(spaceSq p) ≤ p 0 + C

/-- In the tube the phase decays where all momenta are near the cone. -/
def ConeDecay : Prop :=
  ∀ (n : ℕ) (C : ℝ), ∀ z ∈ tube (n + 1), ∃ c > 0, ∃ C' : ℝ, ∀ p : Fin n → E4, (∀ j, √(spaceSq (p j)) ≤ p j 0 + C) →
    c * ‖p‖ ≤ C' - (phase z p).re

/-- The inverse transform in all momenta, as a map of Schwartz functions. It takes products to products. -/
def Transform : Prop :=
  ∀ n : ℕ, ∃ F : 𝓢(Fin n → E4, ℂ) →L[ℂ] 𝓢(Fin n → E4, ℂ), ∀ (s : Fin n → Test) (P : 𝓢(Fin n → E4, ℂ)),
    (∀ p, P p = ∏ j, s j (p j)) → ∀ x, F P x = ∏ j, Band.ofSym (s j) (x j)

/-- A function of the differences, times a function of the first point, is a Schwartz function of all points. -/
def Attach : Prop :=
  ∀ (n : ℕ) (ρ : Test), ∃ A : 𝓢(Fin n → E4, ℂ) →L[ℂ] 𝓢(Fin (n + 1) → E4, ℂ),
    ∀ P y, A P y = ρ (y 0) * P fun j => y j.succ - y j.castSucc

/-- The family of kernels. It follows from the nodes above, see `kernels_of_nodes`. -/
def Kernels : Prop :=
  ∃ β : E4 → ℂ, (∀ p ∈ forwardCone, β p = 1) ∧ ∃ κ : ℝ → Test, (∀ ε > 0, ∀ p, PoincareRep.symbol (κ ε) p = β p * cexp (-(ε * p 0 : ℝ))) ∧
    ∃ ρ : Test, ∫ x, ρ x = 1 ∧ ∀ n : ℕ, ∃ R : (Fin (n + 1) → Fin 4 → ℂ) → 𝓢(Fin (n + 1) → E4, ℂ),
      ContinuousOn R (tube (n + 1)) ∧ (∀ w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => w (R z)) (tube (n + 1))) ∧
      ∀ ε > 0, ∀ x y : Fin (n + 1) → E4, R (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) y =
        ρ (y 0) * ∏ j : Fin n, κ ε ((y j.succ - x j.succ) - (y j.castSucc - x j.castSucc))

/-! ## One theory -/

/-- The distribution is invariant under a common translation. -/
def CommonShift : Prop :=
  ∀ T, Core T → ∀ {k : ℕ} (V : Fin k → T.L) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H), IsSmearing T V Φ → ∀ (a : E4) P,
    ⟪(T.Ω : T.H), Φ (tr (fun _ => a) P)⟫_ℂ = ⟪(T.Ω : T.H), Φ P⟫_ℂ

/-- An average over translations of the fields is a chain with functions of the translations between the fields. -/
def Insertion : Prop :=
  ∀ T, Core T → ∀ (n : ℕ) (V : Fin (n + 1) → T.L) (h : Fin (n + 1) → Test) (s : Fin n → Test) (ρ : Test), ∫ x, ρ x = 1 →
    ∫ a : Fin (n + 1) → E4, (ρ (a 0) * ∏ j : Fin n, s j (a j.succ - a j.castSucc)) *
      ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (V j) (SchwartzMap.compSubConstCLM ℂ (a j) (h j))).prod T.Ω : T.H)⟫_ℂ =
    ⟪(T.Ω : T.H), (chain T n V h s : T.H)⟫_ℂ

/-- `β(H,P) e^{-εH}` is a contraction and tends to one. -/
def Damping : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H), U.SpectrumIn forwardCone →
    ∀ (β : E4 → ℂ) (κ : ℝ → Test), (∀ p ∈ forwardCone, β p = 1) →
      (∀ ε > 0, ∀ p, PoincareRep.symbol (κ ε) p = β p * cexp (-(ε * p 0 : ℝ))) →
      (∀ ε > 0, ∀ v, ‖Band.smear U (κ ε) v‖ ≤ ‖v‖) ∧ ∀ v, Tendsto (fun ε => Band.smear U (κ ε) v) (𝓝[>] 0) (𝓝 v)

/-- The damped chains tend to the product of the fields, in each energy norm. -/
def ChainLimit : Prop :=
  ∀ T, Core T → ∀ (β : E4 → ℂ) (κ : ℝ → Test), (∀ p ∈ forwardCone, β p = 1) →
    (∀ ε > 0, ∀ p, PoincareRep.symbol (κ ε) p = β p * cexp (-(ε * p 0 : ℝ))) →
    ∀ (n : ℕ) (V : Fin (n + 1) → T.L) (h : Fin (n + 1) → Test) (k : ℕ),
      Tendsto (fun ε => (T.U.energy k (chain T n V h fun _ => κ ε) : T.H)) (𝓝[>] 0)
        (𝓝 (T.U.energy k ((List.ofFn fun j => T.field (V j) (h j)).prod T.Ω)))

/-- The statement that is proved: `TubeFunction` for theories without a cyclic vacuum. -/
def TubeCore : Prop :=
  ∀ k, ∃ Ψ : (Fin k → Test) → 𝓢(Fin k → E4, ℂ), ∀ T : Theory, Core T →
    ∀ (V : Fin k → T.L) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H), IsSmearing T V Φ → ∃ G, Continues T V G ∧
      ∀ f, TimeOrdered f → ∫ x, G (euclid x) * ∏ j, f j (x j) = ⟪(T.Ω : T.H), Φ (Ψ f)⟫_ℂ

end Recon
