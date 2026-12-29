import GoT.Lib.Curl
import GoT.Lib.Spectral

/-!
# Shared terms of the draft DAG for route B

DRAFT. Definitions only, nothing is proved. `SYM` is the one with both repairs, approved by the user on 2026-12-29.
Target: upstream `XuGap.NativeSchwartz.gap_of_current_circles` at 1959a5d25. Upstream's charge `bar 1` is a
multiple of our `δ 0` and its scalar is our `φb`, so all statements here are about `φb` and `δ 0`.
MG = `n1/research/mass_gap_20261227`, OA = `n1/research/overlap_adjoint_20261205`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- The coordinates `d₀^(n-i) d₁^i` of the n-th power of a spinor. -/
def mono (n : ℕ) (d : Fin 2 → ℂ) (i : Fin (n + 1)) : ℂ := d 0 ^ (n - i.val) * d 1 ^ i.val

/-- `euc` for complex vectors. -/
def eucC (x : Fin 4 → ℂ) : M2 := ∑ μ, x μ • tm μ

/-- The point at angle `t` on the great circle through `w` in the direction `η`. -/
def arc (w η : E4) (t : ℝ) : E4 := Real.cos t • w + Real.sin t • η

namespace Theory
variable (T : Theory)

/-- Highest weight `n/2` for the undotted rotations. -/
def HighU (n : ℕ) (V : T.L) : Prop :=
  (∀ (z : ℂ) (A : SL2), A.1 = !![z, 0; 0, z⁻¹] → T.rot (A, 1) V = z ^ n • V) ∧
  ∀ (t : ℂ) (A : SL2), A.1 = !![1, t; 0, 1] → T.rot (A, 1) V = V

/-- Highest weight `n/2` for the dotted rotations. -/
def HighD (n : ℕ) (V : T.L) : Prop :=
  (∀ (z : ℂ) (B : SL2), B.1 = !![z, 0; 0, z⁻¹] → T.rot (1, B) V = z ^ n • V) ∧
  ∀ (t : ℂ) (B : SL2), B.1 = !![1, t; 0, 1] → T.rot (1, B) V = V

/-- The mirror image of `LeftScalar`. -/
def RightScalar (n : ℕ) (V : T.L) : Prop :=
  (∀ B, T.rot (1, B) V = V) ∧ ∀ (z : ℂ) (A : SL2), A.1 = !![z, 0; 0, z⁻¹] →
    T.rot (A, 1) V = z ^ n • V

/-- The vacuum value of `φb` is `v`. -/
def Condensate (v : ℂ) : Prop :=
  ∀ h : Test, ⟪(T.Ω : T.H), (T.field T.φb h T.Ω : T.H)⟫_ℂ = v * ∫ x, h x

/-- A linear functional on labels together with the identity, that respects the labels which act as a
number. These are the functionals on upstream's label space `V = (L ⊕ ℂ) / K`. -/
structure Probe where
  lam : ℂ
  ev : T.L →ₗ[ℂ] ℂ
  unit : ∀ V c, (∀ h : Test, T.field V h = (c * ∫ x, h x) • (1 : Module.End ℂ T.U.smooth)) →
    ev V = lam * c

variable {T} in
/-- The value on `z · 1 + V`. -/
def Probe.on (P : T.Probe) (z : ℂ) (V : T.L) : ℂ := P.lam * z + P.ev V

/-- `z(s,w) · 1 + Z(s,w) → 0` with a power of `s`, uniformly in the Euclidean unit direction `w`. Unlike
`Negligible` this sees the constants and all directions, not only time zero. -/
def Small (z : ℝ → E4 → ℂ) (Z : ℝ → E4 → T.L) : Prop :=
  ∀ P : T.Probe, ∃ C δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ s, 0 < s → s ≤ r → ∀ w, ‖w‖ = 1 →
    ‖P.on (z s w) (Z s w)‖ ≤ C * s ^ δ

variable {T} in
/-- The coefficients at the points `± s w / 2`. -/
def ShortDistance.cAt {n m : ℕ} (S : T.ShortDistance n m) (V W : T.L) (s : ℝ) (w : E4) : ℂ :=
  S.c ((s / 2) • w) (-((s / 2) • w)) V W
variable {T} in
def ShortDistance.dAt {n m : ℕ} (S : T.ShortDistance n m) (V W : T.L) (s : ℝ) (w : E4) : T.L :=
  S.D ((s / 2) • w) (-((s / 2) • w)) V W

variable {T} in
/-- `(c, M)` is the average of the coefficients over the directions `w` of the unit sphere `S³`, and it is
covariant under all rotations of all labels. -/
structure ShortDistance.IsMean {n m : ℕ} (S : T.ShortDistance n m) (c : ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ)
    (M : ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L) : Prop where
  mean_c : ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ V ∈ T.dim n, ∀ W ∈ T.dim m,
    c s V W = ⨍ w : Metric.sphere (0 : E4) 1, S.cAt V W s w ∂(volume : Measure E4).toSphere
  mean : ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∀ ℓ : T.L →ₗ[ℂ] ℂ,
    ℓ (M s V W) = ⨍ w : Metric.sphere (0 : E4) 1, ℓ (S.dAt V W s w) ∂(volume : Measure E4).toSphere
  cov_c : ∀ s g V W, c s (T.rot g V) (T.rot g W) = c s V W
  cov : ∀ s g V W, M s (T.rot g V) (T.rot g W) = T.rot g (M s V W)

/-- The descendant one-form `ā_μ = 3 / (2 r a) Q_2 R_μ`. It obeys `Q_1 ā_μ = ∂_μ φb`. The mirror image of
`aform`. [MG Descent (1), (2)] -/
def abar (μ : Fin 4) : T.L := (3 / (2 * T.r * T.a)) • T.δ 1 (T.R μ)

/-- `b_{αα̇,ββ̇}`. -/
def bi2 (b : Fin 4 → Fin 4 → T.L) (α α' β β' : Fin 2) : T.L :=
  ∑ ν, ∑ μ, (tm ν α α' * tm μ β β') • b ν μ

/-- `b` is an antisymmetric primitive of `dā`. It is covariant under all dotted rotations and under the
undotted torus, with one unit of weight more than its indices show. [MG Descent (2), mirror image] -/
def IsPrimitive (b : Fin 4 → Fin 4 → T.L) : Prop :=
  (∀ ν μ, b ν μ ∈ T.dim 8 ∧ b μ ν = -b ν μ ∧
    T.der ν (T.abar μ) - T.der μ (T.abar ν) = T.δ 0 (b ν μ)) ∧
  ∀ (z : ℂ) (A B : SL2), A.1 = !![z, 0; 0, z⁻¹] → ∀ α α' β β',
    T.rot (A, B) (T.bi2 b α α' β β') = (z ^ 2 * (A⁻¹).1 α α * (A⁻¹).1 β β) •
      ∑ γ, ∑ δ, ((B⁻¹).1 α' γ * (B⁻¹).1 β' δ) • T.bi2 b α γ β δ

section Descent
variable {T} {n m : ℕ} (S : T.ShortDistance n m)

/-- `U_μ = ā_μ(x) φb(y) + φb(x) ā_μ(y)`. [MG Descent (3)] -/
def uC (μ : Fin 4) (s : ℝ) (w : E4) : ℂ := S.cAt (T.abar μ) T.φb s w + S.cAt T.φb (T.abar μ) s w
def uD (μ : Fin 4) (s : ℝ) (w : E4) : T.L := S.dAt (T.abar μ) T.φb s w + S.dAt T.φb (T.abar μ) s w

/-- The displacement primitive `V` for `δx = s η / 2`, `δy = -s η / 2`. [MG Descent (4)] -/
def vD (s : ℝ) (w η : E4) : T.L :=
  ∑ ν, ((s / 2 * η ν : ℝ) : ℂ) • (S.dAt (T.abar ν) T.φb s w - S.dAt T.φb (T.abar ν) s w)

/-- The displacement primitive `Z'_μ`. The two products of `ā` are both written with the field at `x` on
the left, so no exchange of fields is used. [MG Descent (4)] -/
def zD (b : Fin 4 → Fin 4 → T.L) (μ : Fin 4) (s : ℝ) (w η : E4) : T.L :=
  ∑ ν, ((s / 2 * η ν : ℝ) : ℂ) • (S.dAt (b ν μ) T.φb s w - S.dAt T.φb (b ν μ) s w +
    S.dAt (T.abar ν) (T.abar μ) s w + S.dAt (T.abar μ) (T.abar ν) s w)
end Descent

/-- `RingAt` for `φb` and `Q_1`. -/
def RingBar (S : T.ShortDistance 6 6) (ξ : ℂ) : Prop :=
  ∃ (Y E : ℝ → T.L) (δ : ℝ) (K : ℕ), 0 < δ ∧
    (∀ s, Y s ∈ T.dim 11 ∧ T.RightScalar 1 (Y s)) ∧
    (∀ s, 0 < s → S.D (pair s) (-pair s) T.φb T.φb - T.δ 0 (Y s) - E s ∈ T.nonscalar) ∧
    (∀ s, 0 < s → ∀ g, T.rot g (T.δ 0 (Y s) + E s) = T.δ 0 (Y s) + E s) ∧
    (∃ C, ∀ s, 0 < s → s ≤ 1 → ‖S.c (pair s) (-pair s) T.φb T.φb - ξ‖ ≤ C * s ^ δ) ∧
    ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ s, 0 < s → s ≤ 1 →
      ‖ℓ (E s)‖ ≤ C * s ^ δ ∧ ‖ℓ (Y s)‖ ≤ C / s ^ K

end Theory

end GoT
