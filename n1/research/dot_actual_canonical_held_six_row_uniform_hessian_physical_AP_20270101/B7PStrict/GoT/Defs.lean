import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-!
# `SYM`: one pure vacuum of N = 1 SU(2) super-Yang-Mills, and the statement of its mass gap

`Theory` is data without axioms. `SYM T` lists what the construction claims for almost every
vacuum sector. `GapOfTheory` says that each such theory has a gap. Nothing here is proved about
the gap. The clauses are consequences of the construction, so `SYM` does not say "this is the
limit of the lattice model". That tie belongs in `Existence`.

Sources are quoted as [Note, Theorem], in `n1/research/overlap_adjoint_20261205` (OA) or
`n1/research/mass_gap_20261227` (MG) on `main` at 0dbd0f4fe. The quoted notes are
unchanged at 145d1c757. See `NOTES.md`.

Conventions
* Space-time points are `x : E4`, `x 0 = t`. `U(x) = exp i (t H - x·P)`.
* Euclidean tensor indices are `Fin 4`. Index `0` is the direction the notes call `4`, with
  `∂₄ = i ∂_t`; index `k = 1,2,3` is space.
* Spin frame: `t⁴ = 1`, `tᵏ = -i σ_k`, `ε₁₂ = 1` for undotted and `-1` for dotted indices.
  Dotted index `0` is the notes' `-`, dotted index `1` is `+`.
* Field dimensions are counted in halves: `dim n` contains the fields of dimension at most `n/2`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix

namespace GoT

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℂ

/-- The subspace topology. Newer Mathlib has this instance. -/
instance : TopologicalSpace SL2 := instTopologicalSpaceSubtype
abbrev Test := 𝓢(E4, ℂ)

/-! ## Spin frame -/

/-- `σ_0 = 1` and the Pauli matrices. -/
def pauli : Fin 4 → M2
  | 0 => 1
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -I; I, 0]
  | 3 => !![1, 0; 0, -1]

/-- The bridge `t^μ_{αβ̇}` between vectors and bispinors. -/
def tm (μ : Fin 4) : M2 := if μ = 0 then 1 else (-I) • pauli μ

/-- `ε_{αβ}` for undotted indices. -/
def eps (i j : Fin 2) : ℂ := if i = j then 0 else if i = 0 then 1 else -1

/-- `ε_{α̇β̇}` for dotted indices. -/
def epsd (i j : Fin 2) : ℂ := -eps i j

/-- The totally antisymmetric tensor with `ε₁₂₃₄ = 1`. Index `0` stands for `4`, so
`lc 0 1 2 3 = -1`. -/
def lc (i j k l : Fin 4) : ℂ :=
  -(Matrix.det (Matrix.of fun a b : Fin 4 => if ![i, j, k, l] a = b then (1 : ℂ) else 0))

/-- The Hermitian matrix `t + x·σ` of a space-time point. -/
def mink (x : E4) : M2 := ∑ μ, (x μ : ℂ) • pauli μ

/-- The matrix `x₄ - i x·σ = Σ x_μ t^μ` of a Euclidean point. Here `x 0` is `x₄`. The rotation
`rot (A, B)` moves points by `euc x ↦ A * euc x * Bᵀ`. The components `∂_{αβ̇}` and `R_{αβ̇}` move with
`A⁻¹` and `B⁻¹`, see `R_vector`. -/
def euc (x : E4) : M2 := ∑ μ, (x μ : ℂ) • tm μ

/-- The Lorentz map of `A`: `mink (lorentz A x) = A * mink x * Aᴴ`, see `mink_lorentz`. -/
def lorentz (A : SL2) : E4 →ₗ[ℝ] E4 where
  toFun x := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => ((pauli μ * (A.1 * mink x * A.1ᴴ)).trace / 2).re
  map_add' x y := by
    ext μ
    simp only [mink, PiLp.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib, Matrix.mul_add,
      Matrix.add_mul, Matrix.trace_add, add_div, add_re]
    rfl
  map_smul' c x := by
    ext μ
    have h : mink (c • x) = (c : ℂ) • mink x := by
      simp only [mink, PiLp.smul_apply, smul_eq_mul, ofReal_mul, Finset.smul_sum, smul_smul]
    simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, PiLp.smul_apply,
      RingHom.id_apply, smul_eq_mul, mul_div_assoc, re_ofReal_mul]
    rfl

theorem mink_lorentz (A : SL2) (x : E4) : mink (lorentz A x) = A.1 * mink x * A.1ᴴ := by
  have herm : (mink x)ᴴ = mink x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mink, pauli, Fin.sum_univ_four]
  have h : (A.1 * mink x * A.1ᴴ)ᴴ = A.1 * mink x * A.1ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, herm,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  change (∑ μ, ((((pauli μ * (A.1 * mink x * A.1ᴴ)).trace / 2).re : ℝ) : ℂ) • pauli μ) = _
  generalize A.1 * mink x * A.1ᴴ = M at h ⊢
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp only [Matrix.conjTranspose_apply, Complex.ext_iff, RCLike.star_def, conj_re, conj_im]
    at h00 h01 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Fin.sum_univ_four, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff] <;>
    constructor <;> linarith [h00.2, h01.1, h01.2, h11.2]

/-! ## Poincaré representations and their smooth vectors -/

/-- A strongly continuous unitary representation of the universal cover of the Poincaré group. -/
structure PoincareRep (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  trans : E4 → H ≃ₗᵢ[ℂ] H
  trans_add : ∀ x y v, trans (x + y) v = trans x (trans y v)
  trans_continuous : ∀ v, Continuous fun x => trans x v
  lor : SL2 →* (H ≃ₗᵢ[ℂ] H)
  lor_continuous : ∀ v, Continuous fun A => lor A v
  covariant : ∀ A x v, lor A (trans x v) = trans (lorentz A x) (lor A v)

namespace PoincareRep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H)

/-- The vectors with a smooth orbit under translations. With the spectrum condition this is
`⋂ D(Hᵏ)`, the domain `𝒟_∞` of [OA Operators §1]. -/
def smooth : Submodule ℂ H where
  carrier := {v | ContDiff ℝ ∞ fun x => U.trans x v}
  zero_mem' := by simpa using contDiff_const
  add_mem' {v w} ha hb := by
    have a : ContDiff ℝ ∞ fun x => U.trans x v := ha
    have b : ContDiff ℝ ∞ fun x => U.trans x w := hb
    simpa using a.add b
  smul_mem' c v hv := by
    have a : ContDiff ℝ ∞ fun x => U.trans x v := hv
    simpa using a.const_smul c

variable {U}

theorem trans_mem {v : H} (hv : v ∈ U.smooth) (y : E4) : U.trans y v ∈ U.smooth := by
  change ContDiff ℝ ∞ fun x => U.trans x (U.trans y v)
  simp only [← U.trans_add]
  exact ContDiff.comp (g := fun x => U.trans x v) hv (contDiff_id.add contDiff_const)

theorem lor_mem {v : H} (hv : v ∈ U.smooth) (A : SL2) : U.lor A v ∈ U.smooth := by
  change ContDiff ℝ ∞ fun x => U.trans x (U.lor A v)
  have h (x : E4) : U.trans x (U.lor A v) = U.lor A (U.trans (lorentz A⁻¹ x) v) := by
    have e := U.covariant A⁻¹ x (U.lor A v)
    have k (w : H) : U.lor A (U.lor A⁻¹ w) = w := by
      simp
    have k' : U.lor A⁻¹ (U.lor A v) = v := by
      simp
    rw [k'] at e
    rw [← e, k]
  simp only [h]
  have c : ContDiff ℝ ∞ fun x => U.trans (lorentz A⁻¹ x) v :=
    ContDiff.comp (g := fun x => U.trans x v) hv
      (LinearMap.toContinuousLinearMap (lorentz A⁻¹)).contDiff
  exact ((U.lor A).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp c

theorem deriv_mem {v : H} (hv : v ∈ U.smooth) (e : E4) :
    fderiv ℝ (fun x => U.trans x v) 0 e ∈ U.smooth := by
  change ContDiff ℝ ∞ fun y => U.trans y (fderiv ℝ (fun x => U.trans x v) 0 e)
  have hv' : ContDiff ℝ ∞ fun x => U.trans x v := hv
  have h (y : E4) : U.trans y (fderiv ℝ (fun x => U.trans x v) 0 e) =
      fderiv ℝ (fun x => U.trans x v) y e := by
    have d0 := (hv'.differentiable (by simp)).differentiableAt (x := (0 : E4)) |>.hasFDerivAt
    have dy := (hv'.differentiable (by simp)).differentiableAt (x := y) |>.hasFDerivAt
    have L := (((U.trans y).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
      ℝ).hasFDerivAt).comp (0 : E4) d0
    have R : HasFDerivAt (fun x => U.trans (y + x) v) (fderiv ℝ (fun x => U.trans x v) y)
        (0 : E4) := by
      have s : HasFDerivAt (fun x : E4 => y + x) (ContinuousLinearMap.id ℝ E4) 0 :=
        (hasFDerivAt_id (0 : E4)).const_add y
      have dy' : HasFDerivAt (fun x => U.trans x v) (fderiv ℝ (fun x => U.trans x v) y)
          (y + 0) := by simpa using dy
      exact HasFDerivAt.comp (0 : E4) (g := fun x => U.trans x v) dy' s
    have q : (fun x => U.trans (y + x) v) = fun x => U.trans y (U.trans x v) :=
      funext fun x => U.trans_add y x v
    rw [q] at R
    exact congrArg (fun T : E4 →L[ℝ] H => T e) (L.unique R)
  simp only [h]
  exact (hv'.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

variable (U)

/-- The derivative of the orbit in the direction `e`, on smooth vectors. -/
def gen (e : E4) : Module.End ℂ U.smooth where
  toFun v := ⟨fderiv ℝ (fun x => U.trans x v) 0 e, deriv_mem v.2 e⟩
  map_add' v w := by
    ext
    have a := (ContDiff.differentiable (show ContDiff ℝ ∞ fun x => U.trans x v from v.2)
      (by simp)).differentiableAt (x := (0 : E4))
    have b := (ContDiff.differentiable (show ContDiff ℝ ∞ fun x => U.trans x w from w.2)
      (by simp)).differentiableAt (x := (0 : E4))
    have := congrArg (fun T : E4 →L[ℝ] H => T e) (fderiv_add a b)
    simpa [Pi.add_def] using this
  map_smul' c v := by
    ext
    have a := (ContDiff.differentiable (show ContDiff ℝ ∞ fun x => U.trans x v from v.2)
      (by simp)).differentiableAt (x := (0 : E4))
    have := congrArg (fun T : E4 →L[ℝ] H => T e) (fderiv_const_smul a c)
    simpa [Pi.smul_def] using this

/-- Energy `P 0 = H` and momentum `P k`, from `U(x) = exp i (t H - x·P)`. -/
def P (μ : Fin 4) : Module.End ℂ U.smooth :=
  (if μ = 0 then -I else I) • U.gen (EuclideanSpace.single μ 1)

/-- `(1 + H)ᵏ`. -/
def energy (k : ℕ) : Module.End ℂ U.smooth := (1 + U.P 0) ^ k

/-- `∫ f(x) exp i (t p⁰ - x·p) dx`, so that `∫ f(x) U(x) dx` is this function of `(H, P)`. -/
def symbol (f : Test) (p : E4) : ℂ :=
  ∫ x, f x * cexp (I * ((x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ : ℝ) : ℂ))

/-- The joint spectrum of `(H, P)` lies in the closed set `S`: each function of `(H, P)` whose
symbol is supported away from `S` is zero. -/
def SpectrumIn (S : Set E4) : Prop :=
  ∀ f : Test, Disjoint (tsupport (symbol f)) S → ∀ v, ∫ x, f x • U.trans x v = 0

end PoincareRep

/-- `|p|²` of the spatial part. -/
def spaceSq (p : E4) : ℝ := ∑ k : Fin 3, p k.succ ^ 2

/-- The closed forward cone. -/
def forwardCone : Set E4 := {p | 0 ≤ p 0 ∧ spaceSq p ≤ p 0 ^ 2}

/-- The point zero and all momenta of invariant mass at least `d`. -/
def gapped (d : ℝ) : Set E4 := {p | p = 0 ∨ 0 ≤ p 0 ∧ d ^ 2 ≤ p 0 ^ 2 - spaceSq p}

/-! ## Test functions -/

/-- All points of the supports are at spacelike distance. -/
def Spacelike (f g : Test) : Prop :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, (x 0 - y 0) ^ 2 < spaceSq (x - y)

/-- The support lies in the double cone `|t| + |x| < ρ`. -/
def InDiamond (ρ : ℝ) (f : Test) : Prop := ∀ x ∈ tsupport f, |x 0| + √(spaceSq x) < ρ

/-- `f = η ⊗ χ` is a localized charge density: `∫ η = 1`, `supp η ⊆ [-τ,τ]`, `χ = 1` on the
ball of radius `r`. [OA Stress, Theorem 1] -/
def ChargeProfile (τ r : ℝ) (f : Test) : Prop :=
  HasCompactSupport f ∧ ∃ (η : ℝ → ℝ) (χ : (Fin 3 → ℝ) → ℝ),
    (∀ x, f x = ((η (x 0) * χ fun k => x k.succ : ℝ) : ℂ)) ∧ tsupport η ⊆ Set.Icc (-τ) τ ∧
    ∫ t, η t = 1 ∧ ∀ y : Fin 3 → ℝ, ∑ k, y k ^ 2 ≤ r ^ 2 → χ y = 1

/-- A sequence of smooth probability densities that shrinks to the point `x`. -/
def ShrinksTo (x : E4) (f : ℕ → Test) : Prop :=
  ∀ n, (∀ y, 0 ≤ (f n y).re ∧ (f n y).im = 0) ∧ ∫ y, f n y = 1 ∧
    tsupport (f n) ⊆ Metric.closedBall x (1 / (n + 1))

/-! ## The data -/

/-- Data of a supersymmetric field theory with a distinguished current multiplet. No axioms. -/
structure Theory where
  /-- Hilbert space. -/
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  U : PoincareRep H
  /-- Vacuum vector. -/
  Ω : U.smooth
  /-- Labels of local fields without the identity: gauge invariant polynomials in the fields and
  their derivatives, modulo fields that act as zero. The notes write `𝒬`. -/
  L : Type
  [group : AddCommGroup L]
  [module : Module ℂ L]
  /-- Labels of dimension at most `n/2`. -/
  dim : ℕ → Submodule ℂ L
  /-- The smeared field `φ_V(h) = ∫ h(x) φ_V(x) dx` on smooth vectors. -/
  field : L →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth
  /-- Euclidean derivatives `∂_μ`, with `∂₄ = i ∂_t` at index `0`. -/
  der : Fin 4 → Module.End ℂ L
  /-- Label of the adjoint field. -/
  star : L →ₛₗ[starRingEnd ℂ] L
  /-- Rotations of undotted and dotted indices. `(A, conj A)` is the Lorentz map of `A`, and
  pairs of unitary matrices are the Euclidean rotations. -/
  rot : SL2 × SL2 →* Module.End ℂ L
  /-- Variation of labels under the undotted charges. -/
  δ : Fin 2 → Module.End ℂ L
  /-- Variation of labels under the dotted charges. -/
  δb : Fin 2 → Module.End ℂ L
  /-- The undotted charges `Q_α`. -/
  Q : Fin 2 → Module.End ℂ U.smooth
  /-- The dotted charges, minus the adjoints of `Q_α` in this frame. -/
  Qb : Fin 2 → Module.End ℂ U.smooth
  /-- Normalization of the supersymmetry algebra. -/
  a : ℝ
  /-- Anomaly coefficients `r` and `r̄`. -/
  r : ℂ
  rb : ℂ
  /-- The chiral gluino bilinear. -/
  φ : L
  /-- The antichiral gluino bilinear. -/
  φb : L
  /-- The axial current. -/
  R : Fin 4 → L
  /-- The supercurrents `J_{μα}`. -/
  J : Fin 4 → Fin 2 → L
  Jb : Fin 4 → Fin 2 → L
  /-- The Euclidean stress tensor. -/
  Θ : Fin 4 → Fin 4 → L

attribute [instance] Theory.normed Theory.inner Theory.complete Theory.group Theory.module

namespace Theory

variable (T : Theory)

/-- Fermion parity of labels, the rotation by `2π`. -/
def par : Module.End ℂ T.L := T.rot (-1, -1)

/-- `V_{ββ̇} = Σ t^μ_{ββ̇} V_μ`. -/
def bi (V : Fin 4 → T.L) (b b' : Fin 2) : T.L := ∑ μ, tm μ b b' • V μ

/-- `∂_{αα̇} = Σ t^μ_{αα̇} ∂_μ`. -/
def dd (α α' : Fin 2) : Module.End ℂ T.L := ∑ μ, tm μ α α' • T.der μ

/-- `Λ_α = Q_α φ` and `Λ̄_α̇ = Q̄_α̇ φ̄`. -/
def lam (α : Fin 2) : T.L := T.δ α T.φ
def lamb (α : Fin 2) : T.L := T.δb α T.φb

/-- `F` and `F̄`, from `Q_α Λ_β = ½ ε_{αβ} F` and its mirror. -/
def F : T.L := (2 : ℂ) • T.δ 0 (T.lam 1)
def Fb : T.L := (-2 : ℂ) • T.δb 0 (T.lamb 1)

def divR : T.L := ∑ μ, T.der μ (T.R μ)

/-- The improvements `𝒞¹ = ∂_ν R_μ - δ_{μν} ∂·R` and `𝒞³ = *dR`. [OA Algebra (5)] -/
def C1 (μ ν : Fin 4) : T.L := T.der ν (T.R μ) - if μ = ν then T.divR else 0
def C3 (μ ν : Fin 4) : T.L := ∑ ρ, ∑ σ, lc μ ν ρ σ • T.der ρ (T.R σ)

/-- The descendant `𝖺_β = 3 / (2 r̄ a ε_{-+}) J̄_{β++}`, which obeys `∂_{β+} φ = Q̄_- 𝖺_β`.
It is defined from the current, not chosen. [OA Curl (2)] -/
def desc (β : Fin 2) : T.L :=
  (3 / (2 * T.rb * T.a * epsd 0 1)) • T.bi (fun μ => T.Jb μ 1) β 1

/-- The curl `∂_{1+} 𝖺₂ - ∂_{2+} 𝖺₁` of the descendant. [OA Curl (2)] -/
def curl : T.L := T.dd 0 1 (T.desc 1) - T.dd 1 1 (T.desc 0)

/-- `B` is invariant under rotations of undotted indices and has dotted weight `n/2`. -/
def LeftScalar (n : ℕ) (B : T.L) : Prop :=
  (∀ A, T.rot (A, 1) B = B) ∧ ∀ (z : ℂ) (D : SL2), D.1 = !![z, 0; 0, z⁻¹] →
    T.rot (1, D) B = z ^ n • B

/-- The span of the parts of labels that are not invariant under rotations. -/
def nonscalar : Submodule ℂ T.L := Submodule.span ℂ {V | ∃ g W, V = T.rot g W - W}

/-- Vectors `φ_{V₁}(h₁) ⋯ φ_{Vₙ}(hₙ) Ω` with compactly supported `hᵢ`, and their span. -/
def localVectors : Submodule ℂ T.U.smooth :=
  Submodule.span ℂ {v | ∃ l : List (T.L × Test), (∀ p ∈ l, HasCompactSupport p.2) ∧
    v = (l.map fun p => T.field p.1 p.2).prod T.Ω}

/-- The energy-momentum tensor `T^{0ν}` in real time: `T⁰⁰ = -Θ₄₄`, `T⁰ᵏ = i Θ₄ₖ`.
[OA Stress (2)] -/
def momentumDensity (ν : Fin 4) : T.L := (if ν = 0 then -1 else I) • T.Θ 0 ν

/-! ## Short distances -/

/-- Pairs of points of a bounded shape: `x ≠ y`, `|x - y| ≤ r₀`, `|x|, |y| ≤ κ |x - y|`. -/
def Shape (κ r₀ : ℝ) : Set (E4 × E4) :=
  {p | p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ r₀ ∧ ‖p.1‖ ≤ κ * dist p.1 p.2 ∧ ‖p.2‖ ≤ κ * dist p.1 p.2}

/-- The expansion at the origin of the product of two fields of dimensions at most `n/2` and
`m/2`: `φ_V(x) φ_W(y) = c(x,y) + φ_{D(x,y)}(0) + O(|x-y|^δ)` between powers of `1 + H`, at
equal times. The coefficients are defined for Euclidean pairs `x ≠ y` and covariant there.
On the plane of time zero Euclidean and real points agree.
[OA Energy norm, Theorem 2 (5), (20) and §6; OA Expansion, Theorem 1] -/
structure ShortDistance (n m : ℕ) where
  order : ℕ
  weight : ℕ
  δ : ℝ
  δ_pos : 0 < δ
  c : E4 → E4 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ
  D : E4 → E4 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L
  D_mem : ∀ x y, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, D x y V W ∈ T.dim order
  /-- Radius of validity for each shape. -/
  r₀ : ℝ → ℝ
  r₀_pos : ∀ κ, 0 < r₀ κ
  /-- The error in the sense of forms on smooth vectors, tested by shrinking densities. -/
  remainder : ∀ κ, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ (r₀ κ) →
    x 0 = 0 → y 0 = 0 → ∀ f g e : ℕ → Test, ShrinksTo x f → ShrinksTo y g → ShrinksTo 0 e →
    ∀ v w : T.U.smooth, ∀ s > 0, ∀ᶠ j in Filter.atTop,
      ‖⟪(w : T.H), (T.field V (f j) (T.field W (g j) v) - c x y V W • v
          - T.field (D x y V W) (e j) v : T.U.smooth)⟫_ℂ‖ ≤
        C * dist x y ^ δ * ‖(T.U.energy weight w : T.H)‖ * ‖(T.U.energy weight v : T.H)‖ + s
  /-- Power bounds and continuity of the coefficients, in each linear coordinate of labels. -/
  growth : ∀ κ, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ (C : ℝ) (K : ℕ),
    ∀ x y, (x, y) ∈ Shape κ (r₀ κ) →
      ‖c x y V W‖ ≤ C / dist x y ^ K ∧ ‖ℓ (D x y V W)‖ ≤ C / dist x y ^ K
  continuous : ∀ κ, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∀ ℓ : T.L →ₗ[ℂ] ℂ,
    ContinuousOn (fun p : E4 × E4 => c p.1 p.2 V W) (Shape κ (r₀ κ)) ∧
    ContinuousOn (fun p : E4 × E4 => ℓ (D p.1 p.2 V W)) (Shape κ (r₀ κ))
  /-- Covariance under Euclidean rotations `(A, B)` with `A, B` unitary. -/
  covariant : ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ x y x' y',
    euc x' = A.1 * euc x * B.1ᵀ → euc y' = A.1 * euc y * B.1ᵀ →
    ∀ V ∈ T.dim n, ∀ W ∈ T.dim m,
      c x' y' (T.rot (A, B) V) (T.rot (A, B) W) = c x y V W ∧
      D x' y' (T.rot (A, B) V) (T.rot (A, B) W) = T.rot (A, B) (D x y V W)

/-- The points `± s e₁ / 2` of time zero. -/
def pair (s : ℝ) : E4 := EuclideanSpace.single 1 (s / 2)

/-- The chiral ring relation with an error power. The rotation average of `φ(x) φ(y)` is
`ξ + Q̄_- Y_s + O(s^δ)`. The averaged coefficient is the invariant part of `D`: it differs from `D` by
an element of `nonscalar` and is itself invariant. Both are needed. Without invariance the invariant part
of `Q̄_- Y_s` may contain a variation under the other charge. `Y_s` may grow like a power as `s → 0`, and
no limit of it is claimed. [OA Ring, Theorem 2 (2), (3)] -/
def RingRelation (S : T.ShortDistance 6 6) : Prop :=
  ∃ (ξ : ℂ) (Y E : ℝ → T.L) (δ : ℝ) (K : ℕ), 0 < δ ∧
    (∀ s, Y s ∈ T.dim 11 ∧ T.LeftScalar 1 (Y s)) ∧
    (∀ s, 0 < s → S.D (pair s) (-pair s) T.φ T.φ - T.δb 0 (Y s) - E s ∈ T.nonscalar) ∧
    (∀ s, 0 < s → ∀ g, T.rot g (T.δb 0 (Y s) + E s) = T.δb 0 (Y s) + E s) ∧
    (∃ C, ∀ s, 0 < s → s ≤ 1 → ‖S.c (pair s) (-pair s) T.φ T.φ - ξ‖ ≤ C * s ^ δ) ∧
    ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ s, 0 < s → s ≤ 1 →
      ‖ℓ (E s)‖ ≤ C * s ^ δ ∧ ‖ℓ (Y s)‖ ≤ C / s ^ K

end Theory

/-! ## The clauses -/

open Theory

/-- What the construction claims for almost every vacuum sector. One pure vacuum, not the
constructed mixture. All constants may depend on the theory and on the fields. -/
structure SYM (T : Theory) : Prop where
  /- State space -/
  /-- `H ≥ |P|`. [OA Sectors, Theorem 3(a)] -/
  spectrum : T.U.SpectrumIn forwardCone
  vacuum_norm : ‖(T.Ω : T.H)‖ = 1
  /-- [OA Sectors, Theorem 1] -/
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
  vacuum_lor : ∀ A, T.U.lor A T.Ω = T.Ω
  /-- The vacuum is unique. False for the constructed mixture. [OA Sectors, Theorem 3(c)] -/
  vacuum_unique : ∀ v, (∀ x, T.U.trans x v = v) → v ∈ Submodule.span ℂ {(T.Ω : T.H)}
  /- Spaces of labels -/
  /-- Finitely many fields up to each dimension. [OA Symmetry §1, Operators Theorem 3(a)] -/
  dim_mono : Monotone T.dim
  dim_finite : ∀ n, FiniteDimensional ℂ (T.dim n)
  dim_top : ∀ V, ∃ n, V ∈ T.dim n
  /-- Dimension counting. [OA Symmetry, Theorem 1] -/
  der_dim : ∀ μ n, ∀ V ∈ T.dim n, T.der μ V ∈ T.dim (n + 2)
  star_dim : ∀ n, ∀ V ∈ T.dim n, T.star V ∈ T.dim n
  rot_dim : ∀ g n, ∀ V ∈ T.dim n, T.rot g V ∈ T.dim n
  δ_dim : ∀ α n, ∀ V ∈ T.dim n, T.δ α V ∈ T.dim (n + 1) ∧ T.δb α V ∈ T.dim (n + 1)
  /-- `rot` is the complex polynomial representation that contains both the Lorentz action and
  the Euclidean one. [OA Operators, Theorem 3(a); Symmetry, Theorem 2(b)] -/
  rot_poly : ∀ (V : T.L) (ℓ : T.L →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
    ∀ A B : SL2, ℓ (T.rot (A, B) V) =
      p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2
  /- Fields on smooth vectors -/
  /-- Polynomial energy bounds. [OA Operators, Theorem 2 (5)] -/
  field_bound : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖
  /-- A field that acts as zero is zero. [OA Sectors, Theorem 5] -/
  field_injective : ∀ V, (∀ h : Test, HasCompactSupport h → T.field V h = 0) → V = 0
  /-- [OA Operators, Theorem 2] -/
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  /-- `φ_{∂V}(h) = -φ_V(∂h)` with `∂₄ = i ∂_t`. [OA Symmetry (2), Operators Theorem 4(a)] -/
  field_der : ∀ V μ (h h' : Test),
    (∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) →
    T.field (T.der μ V) h = (if μ = 0 then -I else -1) • T.field V h'
  /-- Translation covariance. [OA Operators, Theorem 2] -/
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)
  /-- Lorentz covariance. [OA Operators, Theorem 3 (6)] -/
  field_lor : ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj →
    (∀ x, h' (lorentz A x) = h x) → ∀ v : T.U.smooth,
    T.U.lor A (T.field V h v) =
      (T.field (T.rot (A, A') V) h' ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)
  /-- Graded locality on smooth vectors. Nothing is said about closures or bounded functions of
  the fields. [OA Operators, Theorem 3 (7)] -/
  local_even : ∀ V W, T.par V = V → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = T.field W g * T.field V f
  local_odd : ∀ V W, T.par V = -V → T.par W = -W → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = -(T.field W g * T.field V f)
  /-- Local vectors are dense in each energy norm, for the algebra of **all** fields.
  [OA Operators, Theorem 3(c); Sectors, Theorem 3(a)] -/
  cyclic : ∀ v k, ∀ s > 0, ∃ w ∈ T.localVectors,
    ‖(T.U.energy k (v - w) : T.H)‖ < s
  /- Supersymmetry -/
  a_pos : 0 < T.a
  /-- `Q̄_α = -Q_α*` in this frame. [OA Operators, Theorem 4] -/
  charge_star : ∀ α (v w : T.U.smooth),
    ⟪(w : T.H), (T.Qb α v : T.H)⟫_ℂ = -⟪(T.Q α w : T.H), (v : T.H)⟫_ℂ
  charge_vacuum : ∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0
  charge_anti : ∀ α β, T.Q α * T.Q β + T.Q β * T.Q α = 0
  /-- `{Q_α, Q_β*} = a (H + P·σ)_{αβ}`. [OA Forward cone (30); Sectors, Theorem 3(b)] -/
  charge_mixed : ∀ α β, T.Q α * T.Qb β + T.Qb β * T.Q α =
    -(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ
  /-- Spinor covariance of the charges. [OA Symmetry, Theorem 2(c), Theorem 4(b)] -/
  charge_lor : ∀ (A : SL2) α (v : T.U.smooth),
    T.U.lor A (T.Q α v) =
      ∑ β, (A⁻¹).1 α β • (T.Q β ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)
  /-- The graded commutator of a charge with a field is the varied field, for all dimensions.
  [OA Operators, Theorem 4 (8)] -/
  variation : ∀ α V (h : Test), T.Q α * T.field V h - T.field (T.par V) h * T.Q α = T.field (T.δ α V) h ∧
    T.Qb α * T.field V h - T.field (T.par V) h * T.Qb α = T.field (T.δb α V) h
  /- The current multiplet -/
  φ_dim : T.φ ∈ T.dim 6 ∧ T.φb ∈ T.dim 6
  R_dim : ∀ μ, T.R μ ∈ T.dim 6
  J_dim : ∀ μ α, T.J μ α ∈ T.dim 7 ∧ T.Jb μ α ∈ T.dim 7
  Θ_dim : ∀ μ ν, T.Θ μ ν ∈ T.dim 8
  φ_scalar : ∀ g, T.rot g T.φ = T.φ ∧ T.rot g T.φb = T.φb
  /-- [OA Symmetry, Theorem 2; Algebra, Theorem 2] -/
  R_vector : ∀ A B α β, T.rot (A, B) (T.bi T.R α β) =
    ∑ α', ∑ β', ((A⁻¹).1 α α' * (B⁻¹).1 β β') • T.bi T.R α' β'
  /-- [OA Algebra (13)] -/
  chiral : ∀ α, T.δb α T.φ = 0 ∧ T.δ α T.φb = 0
  /-- The adjoint exchanges the two bilinears. [OA Sectors, after Theorem 4] -/
  φ_star : ∃ c : ℂ, T.star T.φ = c • T.φb
  /-- The adjoint exchanges the parts of `J̄` and `J` of highest spin. This gives the mirror image
  of the curl identity. [MG Sector §1, from OA Algebra, Theorem 2, and Symmetry, Theorem 3] -/
  J_star : ∃ c : ℂ, ∀ α β γ,
    T.star (T.bi (fun μ => T.Jb μ γ) β α + T.bi (fun μ => T.Jb μ α) β γ) =
      c • (T.bi (fun μ => T.J μ γ) α β + T.bi (fun μ => T.J μ α) γ β)
  /-- The supercurrents are the variations of the axial current. [OA Algebra (17)] -/
  δR : ∀ α β β', T.δ α (T.bi T.R β β') =
    T.bi (fun μ => T.J μ α) β β' - (4 * T.r / 3 * eps α β) • T.lamb β'
  δbR : ∀ α β β', T.δb α (T.bi T.R β β') =
    -T.bi (fun μ => T.Jb μ α) β β' + (4 * T.rb / 3 * epsd α β') • T.lam β
  /-- Their spinor traces are the anomaly. [OA Algebra (17)] -/
  J_trace : ∀ α β β', T.bi (fun μ => T.J μ α) β β' - T.bi (fun μ => T.J μ β) α β' =
    (2 * T.r * eps α β) • T.lamb β'
  Jb_trace : ∀ α β β', T.bi (fun μ => T.Jb μ α) β β' - T.bi (fun μ => T.Jb μ β') β α =
    (2 * T.rb * epsd α β') • T.lam β
  /-- The stress tensor is the mixed variation up to improvements. [OA Algebra (17)] -/
  δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)
  δJb : ∀ α μ α', T.δ α (T.Jb μ α') = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)
  /-- The trace anomaly. The trace of the conserved stress tensor is tied to `F`; it is not set to zero.
  [OA Algebra (18)] -/
  trace : ∑ μ, T.Θ μ μ + (3 / 2 : ℂ) • T.divR = -(T.rb / T.a) • T.F
  trace_mirror : ∑ μ, T.Θ μ μ - (3 / 2 : ℂ) • T.divR = -(T.r / T.a) • T.Fb
  /-- [OA Algebra, Theorem 3] -/
  r_ne : T.r ≠ 0
  rb_ne : T.rb ≠ 0
  F_ne : T.F ≠ 0
  Fb_ne : T.Fb ≠ 0
  /-- [OA Algebra §1; Stress, Lemma 1] -/
  Θ_symm : ∀ μ ν, T.Θ μ ν = T.Θ ν μ
  Θ_conserved : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0
  Θ_star : ∀ μ ν, T.star (T.Θ μ ν) = (if μ = 0 ↔ ν = 0 then 1 else -1 : ℂ) • T.Θ μ ν
  /-- The localized energy and momentum translate **every** local field, not only the multiplet.
  MG Sector §2 states this for all fields and large radius. OA Stress, Theorem 1 (8) has the radius
  `2ρ + τ`, but only for the multiplet. For all fields this radius follows from OA Operators,
  Theorem 4 (8), (9) by the Jacobi identity, as in OA Stress (9). No note writes that step out. -/
  stress_charge : ∀ ν V (h f : Test) (ρ τ r : ℝ), InDiamond ρ h → 2 * ρ + τ < r →
    ChargeProfile τ r f →
    T.field (T.momentumDensity ν) f * T.field V h - T.field V h * T.field (T.momentumDensity ν) f =
      T.U.P ν * T.field V h - T.field V h * T.U.P ν
  /- Dynamics -/
  /-- The curl identity, for the supercurrent of the same multiplet. This is an input on the
  interaction: the free curl, taken without the factor `1 / r̄` of `desc`, is not such a variation.
  `B` is a highest weight vector: the rotations that fix the dotted index `+` fix it. With its weight this
  makes it a component of a field of dotted spin 2, as in the source, (a) and (c).
  The source also shows `curl ≠ 0` and that `B` is unique; neither is recorded. [OA Curl, Theorem 1(c)] -/
  curl_exact : ∃ B ∈ T.dim 8, T.LeftScalar 4 B ∧
    (∀ (t : ℂ) (D : SL2), D.1 = !![1, t; 0, 1] → T.rot (1, D) B = B) ∧ T.curl = T.δb 0 B
  /-- Undotted rotations act trivially on the cohomology of `Q̄_-`. [OA Ring, Theorem 1(a)] -/
  rotation_trivial : ∀ n, ∀ V ∈ T.dim (n + 1), T.δb 0 V = 0 → ∀ A,
    ∃ W ∈ T.dim n, T.rot (A, 1) V - V = T.δb 0 W
  /-- Short-distance expansion with an error power in energy norm.
  [OA Energy norm, Theorem 2 and §6] -/
  expansion : ∀ n m, Nonempty (T.ShortDistance n m)
  /-- [OA Ring, Theorem 2] -/
  ring : ∃ S : T.ShortDistance 6 6, T.RingRelation S
  /-- The gluino condensate of this vacuum is not zero. `φ` is the field of the anomaly equation.
  That the value is a constant is OA Sectors, Theorem 4(b), which does not show that it is nonzero.
  MG Nonvanishing (1) gives `ξ > 0` for the whole theory, and MG Separated descent (5) gives
  `v² = ξ` in almost every sector. -/
  condensate : ∃ v : ℂ, v ≠ 0 ∧ ∀ h : Test,
    ⟪(T.Ω : T.H), (T.field T.φ h T.Ω : T.H)⟫_ℂ = v * ∫ x, h x

/-! ## The conclusion -/

/-- There is `d > 0` such that `H ≥ d` on smooth vectors orthogonal to the vacuum, and the joint
spectrum of energy and momentum is the point zero and part of `{p⁰ ≥ 0, p² ≥ d²}`.
`d` depends on the theory. [MG Sector (2)] -/
def MassGap (T : Theory) : Prop :=
  ∃ d : ℝ, 0 < d ∧ T.U.SpectrumIn (gapped d) ∧
    ∀ v : T.U.smooth, ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 →
      d * ‖(v : T.H)‖ ^ 2 ≤ (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re

/-- Every theory that satisfies `SYM` has a mass gap. -/
def GapOfTheory : Prop := ∀ T : Theory, SYM T → MassGap T

end GoT
