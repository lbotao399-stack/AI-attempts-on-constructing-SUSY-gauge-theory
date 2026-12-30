import LatticeDag.Split.Charges.Running
import Recon.Stmt.Kernel

/-!
# The parts of `LinearDilation`

The field `u` stands at the point `0`, the dilation current flows through a sphere around it, and the other fields are a word `l` away from `0`. The expansion of the product of `Θ` and `u`
shows that this flux is one field `Δ u` at `0`, up to a number. The fields of the word are written in the order `u`, `Θ`, `l`; this is allowed because `u` is even.
-/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.RingSplit

namespace Recon.Flow

variable {T : Theory}

/-- A separated word away from the point `0`. -/
def Good (l : Word T.L) : Prop := SepA (tests l) ∧ ∀ f ∈ tests l, (0 : E4) ∉ tsupport f

/-- `F` is one near `0` and vanishes near the supports of `l`. -/
def Hole (l : Word T.L) (F : Test) : Prop :=
  HasCompactSupport F ∧ (∀ᶠ x in 𝓝 (0 : E4), F x = 1) ∧ ∀ f ∈ tests l, Disjoint (tsupport F) (tsupport f)

/-- The flux of `Σ_ν x_ν Θ_μν` through the shell of `F`, beside `u` smeared with `g` and the word `l`. -/
def Fl (T : Theory) (ω : Word T.L → ℂ) (l : Word T.L) (F : Test) (u : T.L) (g : Test) : ℂ :=
  ∑ μ, ∑ ν, ω ((u, g) :: (T.Θ μ ν, Decay.xT ν (partialT μ F)) :: l)

/-- `a U` is the value of the field `U` at the point `0` beside `l`. -/
def AtZero (T : Theory) (ω : Word T.L → ℂ) (l : Word T.L) (a : T.L →ₗ[ℂ] ℂ) : Prop :=
  ∀ U, ∀ e : ℕ → Test, ShrinksTo 0 e → Tendsto (fun j => ω ((U, e j) :: l)) atTop (𝓝 (a U))

/-- Finitely many words with coefficients. The numbers cancel, and on the fields of dimension at most 7 the sum is a functional `ℓ` that vanishes below dimension 4. -/
structure Family (T : Theory) (ω : Word T.L → ℂ) {N : ℕ} (l : Fin N → Word T.L) (c : Fin N → ℂ) (ℓ : T.L →ₗ[ℂ] ℂ) : Prop where
  good : ∀ j, Good (l j)
  number : ∑ j, c j * ω (l j) = 0
  value : ∃ a : Fin N → T.L →ₗ[ℂ] ℂ, (∀ j, AtZero T ω (l j) (a j)) ∧ ∀ U ∈ T.dim 14, ∑ j, c j * a j U = ℓ U
  low : ∀ U ∈ T.dim 7, ℓ U = 0

/-- **D1.** The flux beside a field at the point `0` exists and is linear in the field. From `PointInsert` with one point and the word `(Θ, k) :: l`. -/
def FluxPoint : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), Clauses T K → Rep K ω → ∀ (l : Word T.L) (F : Test), Good l → Hole l F →
  ∃ b : T.L →ₗ[ℂ] ℂ, ∀ (u : T.L) (e : ℕ → Test), ShrinksTo 0 e → Tendsto (fun j => Fl T ω l F u (e j)) atTop (𝓝 (b u))

/-- **D2.** The flux does not depend on the shell. From `noflux` for the difference of the two cutoffs. -/
def CutFree : Prop := ∀ (T : Theory) (ω : Word T.L → ℂ), WardLabels.Local T ω → (∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) → ∑ μ, T.Θ μ μ = 0 →
  ∀ (l : Word T.L) (F F' : Test), Good l → Hole l F → Hole l F' → ∀ u, T.par u = u → ∀ e : ℕ → Test, ShrinksTo 0 e →
    ∀ᶠ j in atTop, Fl T ω l F u (e j) = Fl T ω l F' u (e j)

/-- **D3.** The flux beside a field at `0` is the integral of the function of the two points. From `PointInsert` with two points. -/
def FluxKernel : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), Clauses T K → Rep K ω → ∀ l : Word T.L, Good l →
  ∃ G : Fin 4 → Fin 4 → T.L → E4 → ℂ,
    (∀ μ ν u, ContinuousOn (G μ ν u) {y | y ≠ 0 ∧ ∀ f ∈ tests l, y ∉ tsupport f}) ∧
    (∀ μ ν u y, y ≠ 0 → (∀ f ∈ tests l, y ∉ tsupport f) → ∀ f g : ℕ → Test, ShrinksTo 0 f → ShrinksTo y g →
      Tendsto (fun j => ω ((u, f j) :: (T.Θ μ ν, g j) :: l)) atTop (𝓝 (G μ ν u y))) ∧
    ∀ F, Hole l F → ∀ u, ∀ e : ℕ → Test, ShrinksTo 0 e →
      Tendsto (fun j => Fl T ω l F u (e j)) atTop (𝓝 (∑ μ, ∑ ν, ∫ y : E4, G μ ν u y * Decay.xT ν (partialT μ F) y))

/-- **D4.** Beside a family, the product of `u` at `0` and `Θ` at `y` is smaller than `|y|⁻⁴` by a positive power. From `SharpRemainder` with `V = u`, `W = Θ`, `N = 7`:
`(7 - 1 - 14)/2 + δ = δ - 4`. The number cancels, and `D` is seen only by `ℓ`. -/
def FamilyBound : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), Clauses T K → Rep K ω → SharpRemainder T ω 6 8 14 → (∀ μ ν, T.Θ μ ν ∈ T.dim 8) →
  ∀ (N : ℕ) (l : Fin N → Word T.L) (c : Fin N → ℂ) (ℓ : T.L →ₗ[ℂ] ℂ), Family T ω l c ℓ → ∀ u ∈ T.dim 6, ∀ μ ν, ∃ C δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧
    ∀ y : E4, y ≠ 0 → ‖y‖ ≤ ρ → ∀ g : Fin N → ℂ,
      (∀ j, ∀ f h : ℕ → Test, ShrinksTo 0 f → ShrinksTo y h → Tendsto (fun i => ω ((u, f i) :: (T.Θ μ ν, h i) :: l j)) atTop (𝓝 (g j))) →
      ‖∑ j, c j * g j‖ ≤ C * ‖y‖ ^ (δ - 4)

/-- **D5.** Beside a family there is no flux: by D2 the shell may shrink to `0`, and by D3 and D4 the flux through a shell of size `r` is `O(r^δ)`. -/
def Vanish : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), Clauses T K → Rep K ω → WardLabels.Local T ω → SharpRemainder T ω 6 8 14 →
  (∀ μ ν, T.Θ μ ν ∈ T.dim 8) → (∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) → ∑ μ, T.Θ μ μ = 0 →
  ∀ (N : ℕ) (l : Fin N → Word T.L) (c : Fin N → ℂ) (ℓ : T.L →ₗ[ℂ] ℂ), Family T ω l c ℓ → ∀ F, (∀ j, Hole (l j) F) → ∀ u ∈ T.dim 6, T.par u = u → ∀ b : Fin N → ℂ,
    (∀ j, ∀ e : ℕ → Test, ShrinksTo 0 e → Tendsto (fun i => Fl T ω (l j) F u (e i)) atTop (𝓝 (b j))) → ∑ j, c j * b j = 0

/-- `W` is the variation of `u` at the point `0`, beside one other field. -/
def Varies (T : Theory) (ω : Word T.L → ℂ) (u W : T.L) : Prop := ∀ (v : T.L) (h F : Test), Good [(v, h)] → Hole [(v, h)] F → ∀ e : ℕ → Test, ShrinksTo 0 e →
  Tendsto (fun j => Fl T ω [(v, h)] F u (e j) - ω [(W, e j), (v, h)]) atTop (𝓝 0)

/-- **D6.** The flux around an even field of dimension at most three is a linear map of the field, with values of dimension at most `7/2`. From D1, D2, D5 and `SeparatingWords`. -/
def PointAct : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), NeutralExp.Base T → Clauses T K → Rep K ω → WardLabels.Local T ω → SharpRemainder T ω 6 8 14 →
  (∀ μ ν, T.Θ μ ν ∈ T.dim 8) → (∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) → ∑ μ, T.Θ μ μ = 0 →
  ∃ Δ : Module.End ℂ T.L, ∀ u ∈ T.dim 6, T.par u = u → Δ u ∈ T.dim 7 ∧ Varies T ω u (Δ u)

/-- **D7.** From the point `0` to a smeared field: move each point of the support of `g` to `0`, and use the Ward identity of `Θ` for the part of the shift. -/
def SmearedAct : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), Clauses T K → Rep K ω → WardLabels.Local T ω → (∀ ν, Ward T ω (fun μ => T.Θ μ ν) (T.der ν)) →
  ∀ u W : T.L, T.par u = u → Varies T ω u W → Decay.Dilates T ω u W

/-- **D8.** The variation of an even field is even: `Θ` is even, the rotation by `2π` does not change a word, and two-point functions determine a label. -/
def EvenAct : Prop := ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), Clauses T K → Rep K ω → (∀ V, (∀ (W : T.L) (g h : Test), SepA [g, h] → ω [(V, g), (W, h)] = 0) → V = 0) →
  (∀ μ ν, T.par (T.Θ μ ν) = T.Θ μ ν) → ∀ u W : T.L, T.par u = u → Decay.Dilates T ω u W → T.par W = W

end Recon.Flow
