import TargetReconstruction.Statements.FluxInputs

/-!
# Full rotations from the right angles and the stress tensor: statements (Step 17)

The lattice has the translations and the right angles. `RotationFromStress` says that the Euclidean correlations then have all rotations of `SU(2) × SU(2)`, for all labels, if there is a stress tensor
among the labels whose flux around each field is the infinitesimal motion of this field. `ConeFromFlux` gives the forward cone that this proof needs, from the flux of the supercurrent and the right angles.
Both are closed statements about `G` and the labels. No renormalization group and no lattice occurs. `RotationFromStress` is proved in
`TargetReconstruction/RotationFromStress.lean`; `ConeFromFlux` in `TargetReconstruction/ConeFromFlux.lean`.

| hypothesis | step of the paper |
|---|---|
| `RightAngles`: `Euclidean` with the right angles in place of all rotations | 14 to 16, 18, 20; the action on the labels: 17 |
| `StressLaws.conserved`, `symmetric`, `tensor`, `star` | 26 (a) and 27 (a) |
| `StressLaws.momentum`, `spin`: the flux beside all words, for all labels | 27 (a); the notes prove it as Theorem 1 of `overlap_schedule_symmetry_dec26.md`, without a condition on the vacuum energy |
| `StressLaws.generator`: the matrices of the flux are the generators of `o.rot` | 17 |
| `EuclideanCone` | 19 (b); here from `ConeFromFlux` |
| `LabelLaws`, `FluxLaws` | 26 (a), 27 (a), 30 (a) |

**The proof on paper.** The flux of the angular current through a large surface is the infinitesimal rotation `A` of a word `W`. It does not depend on the surface.

1. Split `W` by the even changes of signs of the axes. On the invariant part a rotation by `π` changes the sign of the current and not `W`, so `A = 0`.
2. On the other parts reflection positivity for the four axes and the cone give the rate `r⁻² (log r)^(1/2)` for the vectors of `W` at the distance `r`. A tail with mass zero would have a positive norm for each axis.
3. The vectors of the stress tensor have the rate `r⁻³`: a conserved positive two-point function with the right angles has no part of degree zero or two in the momenta.
4. So the flux is at most `R³ R⁻³ R⁻² (log R)^(1/2)`, and `A = 0`. Integration along one-parameter groups gives `rotation`.

This differs from the paper, which first shows the covariance of the two-point functions of the current multiplet, with an estimate at short distance.

**No circle.** `Reconstruction`, `ChargeExtension`, `SectorWard` and `WardFromFlux` assume all rotations or a theory with Lorentz covariance. The proofs of the statements here must not use them, nor locality in real time.
`ConeFromCharges` may be used.

This file has definitions only, except for the record `RightAngles.toEuclidean`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Right angles and the cone -/

/-- The rotation of `Paper.Space` that belongs to `(A,B)` is the matrix `R`. -/
def Turns (A B : SL2) (R : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ y : Space, quaternion (WithLp.toLp 2 (R *ᵥ y.ofLp)) = A.val * quaternion y * B.valᵀ

/-- `(A,B)` maps each axis to an axis. These are the 384 lifts of the 192 proper signed permutations of the axes. -/
def RightAngle (A B : SL2) : Prop :=
  A.val ∈ unitaryGroup (Fin 2) ℂ ∧ B.val ∈ unitaryGroup (Fin 2) ℂ ∧ ∃ R, Turns A B R ∧ ∀ μ ν, R μ ν = 0 ∨ R μ ν = 1 ∨ R μ ν = -1

/-- **`Euclidean` with the right angles only.** All clauses are those of `Euclidean`, except for `rotation`. -/
structure RightAngles (o : Ops V) (G : Points V) : Prop where
  empty : ∀ y v, G 0 y v = 1
  /-- Smooth functions at different points (Step 17; for its source see `Statements/PeriodicLimit.lean`). -/
  smooth : ∀ k v, ContDiffOn ℝ ∞ (fun y => G k y v) {y | Function.Injective y}
  /-- Statistics: neighbours can be exchanged. -/
  even : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ v y, Function.Injective y → o.par (v i) = v i →
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) = G k y v
  odd : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ v y, Function.Injective y → o.par (v i) = -v i → o.par (v j) = -v j →
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) = -G k y v
  /-- Translations (Step 15, *paper*). -/
  translation : ∀ k (a : Space) y v, Function.Injective y → G k (fun j => y j + a) v = G k y v
  /-- The right angles only. They are symmetries of the lattice (Step 15, *paper*). That the signed action of the lattice on the renormalized fields is the action `o.rot` at the right angles is the paragraph
  "Quarter turns on the common coefficient space" of Step 17, *paper*. It is an input here. -/
  rotation : ∀ k (A B : SL2), RightAngle A B → ∀ y y' : Fin k → Space, Function.Injective y → (∀ j, quaternion (y' j) = A.val * quaternion (y j) * B.valᵀ) →
    ∀ v, G k y' (fun j => o.rot (A,B) (v j)) = G k y v
  /-- Reflection positivity (Step 18), reality, and a bound for large times. -/
  positive : ∀ n (c : Fin n → ℂ) (w w' : Fin n → Word V), (∀ i, Past (w i)) → (∀ i, Reflected o (w i) (w' i)) →
    0 ≤ (form G c c w' w).re
  real : ∀ w w', Decreasing w → Reflected o w w' → value G w' = conj (value G w)
  bounded : ∀ (w w' : Word V) (wt : ℝ → Word V), Past w → Reflected o w w' → (∀ t ≥ 0, Earlier t w (wt t)) →
    ∃ C : ℝ, ∀ t ≥ 0, ‖value G (w' ++ wt t)‖ ≤ C
  /-- The operations agree with each other up to labels whose field is zero. -/
  null_star : ∀ v, IsNull G v → IsNull G (o.star v)
  null_rot : ∀ g v, IsNull G v → IsNull G (o.rot g v)
  star_star : ∀ v, IsNull G (o.star (o.star v) - v)
  star_rot : ∀ A B A' B' : SL2, IsConj B A' → IsConj A B' → ∀ v, IsNull G (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))
  /-- Energy bounds (Step 20): a field near time zero between two vectors at the distance `ε` from it has a norm that grows at most like a power
  of `1/ε`. -/
  bound : ∀ v, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ ε, 0 < ε → ε ≤ 1 → ∀ h : Test, HasCompactSupport h →
    (∀ x ∈ tsupport h, |x 3| ≤ ε/2) → ∀ n m (c : Fin n → ℂ) (d : Fin m → ℂ) (w w' e : Fin n → Word V) (u u' e' : Fin m → Word V),
      (∀ i, Past (w i) ∧ Reflected o (w i) (w' i) ∧ ∃ l, Earlier ε (w i) l ∧ Reflected o l (e i)) →
      (∀ j, Past (u j) ∧ Reflected o (u j) (u' j) ∧ Earlier ε (u j) (e' j)) →
      ‖form G c d e fun j => (v,h) :: e' j‖ ≤ C / ε^N * s.sup (schwartzSeminormFamily ℂ Space ℂ) h *
        √(form G c c w' w).re * √(form G d d u' u).re

/-- With all rotations these are the properties `Euclidean`. -/
theorem RightAngles.toEuclidean {o : Ops V} {G : Points V} (h : RightAngles o G)
    (r : ∀ k (A B : SL2), A.val ∈ unitaryGroup (Fin 2) ℂ → B.val ∈ unitaryGroup (Fin 2) ℂ → ∀ y y' : Fin k → Space,
      Function.Injective y → (∀ j, quaternion (y' j) = A.val * quaternion (y j) * B.valᵀ) → ∀ v, G k y' (fun j => o.rot (A,B) (v j)) = G k y v) :
    Euclidean o G where
  empty := h.empty
  smooth := h.smooth
  even := h.even
  odd := h.odd
  translation := h.translation
  rotation := r
  positive := h.positive
  real := h.real
  bounded := h.bounded
  null_star := h.null_star
  null_rot := h.null_rot
  star_star := h.star_star
  star_rot := h.star_rot
  bound := h.bound

/-- `w'` is `w` moved by `a`. -/
def Moved (a : Space) (w w' : Word V) : Prop := List.Forall₂ (fun e e' => e'.1 = e.1 ∧ ∀ x : Space, e'.2 (x + a) = e.2 x) w w'

/-- **The forward cone, for the Euclidean correlations** (Step 19 (b), *paper*). If `F` is a combination of words in the past and `L` the Laplace operator in a common translation of its points, then `⟨F, L F⟩ ≥ 0`.
In the Hilbert space of the correlations this is `⟨F, (H² - P²) F⟩ ≥ 0`, since the derivative in the time is `H` and those in space are `-i P`. For all `F` together it is `H ≥ |P|`. -/
def EuclideanCone (o : Ops V) (G : Points V) : Prop :=
  ∀ n (c : Fin n → ℂ) (w w' : Fin n → Word V) (m : Space → Fin n → Word V), (∀ i, Past (w i)) → (∀ i, Reflected o (w i) (w' i)) → (∀ a i, Moved a (w i) (m a i)) →
    0 ≤ (∑ μ, iteratedDeriv 2 (fun t : ℝ => form G c c w' (m (t • EuclideanSpace.single μ 1))) 0).re

/-! ## The stress tensor -/

/-- The flux of the vector field `F` out of the box `|x_μ - c_μ| ≤ r`. -/
def fluxOut (F : Fin 4 → Space → ℂ) (c : Space) (r : ℝ) : ℂ :=
  ∑ μ : Fin 4, ∫ p in Set.Icc (fun _ : Fin 3 => -r) fun _ => r,
    (F μ (c + WithLp.toLp 2 (μ.insertNth r p : Fin 4 → ℝ)) - F μ (c + WithLp.toLp 2 (μ.insertNth (-r) p : Fin 4 → ℝ)))

/-- The rotation by the angle `t` in the plane `ρ σ`. Its derivative at `t = 0` moves the function `f` by `x_ρ ∂_σ f - x_σ ∂_ρ f`. -/
def planar (ρ σ : Fin 4) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun μ ν =>
  if μ = ρ then (if ν = ρ then Real.cos t else if ν = σ then -Real.sin t else 0)
  else if μ = σ then (if ν = σ then Real.cos t else if ν = ρ then Real.sin t else 0) else if μ = ν then 1 else 0

/-- **The stress tensor and its flux**, for the Euclidean correlations at different points. `T μ ν` are the Euclidean components: `T 3 3` is the energy density up to its sign, and `T 3 k` contains one factor `I` against the
component in real time. The normalization is that of `momentum`. No covariance beyond the right angles is asked, and no estimate. The vacuum value of `T` does not matter.

`S ρ σ` is the matrix on the labels that belongs to the flux of the angular current. -/
structure StressLaws (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ) : Prop where
  /-- (Step 26 (a), *paper*.) -/
  symmetric : ∀ μ ν, IsNull G (T μ ν - T ν μ)
  /-- The stress tensor is conserved beside other fields at a distance (Steps 26 (a) and 27 (a), *paper*). -/
  conserved : ∀ ν k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
    ∑ μ, deriv (fun t : ℝ => G k (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i (T μ ν))) 0 = 0
  /-- A tensor of rank two under the right angles (Step 17, *paper*, as `RightAngles.rotation`). -/
  tensor : ∀ A B R, RightAngle A B → Turns A B R → ∀ μ ν, IsNull G (o.rot (A,B) (T μ ν) - ∑ κ, ∑ l, ((R κ μ * R l ν : ℝ) : ℂ) • T κ l)
  /-- The components in real time are Hermitian (Step 18, *paper*, with the signs of the reflected stress tensor in Step 17). -/
  star : ∀ μ ν, IsNull G (o.star (T μ ν) - ((if μ = 3 then -1 else 1) * (if ν = 3 then -1 else 1) : ℂ) • T μ ν)
  /-- **The flux of the momentum** around the field `u i` is its derivative, beside all fields and for all labels (Step 27 (a), *paper*). This is the Ward identity of the renormalization group, together with `spin`. -/
  momentum : ∀ σ k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
    Tendsto (fun r => fluxOut (fun μ p => G (k+1) (Fin.cons p x) (Fin.cons (T μ σ) u)) (x i) r) (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ => G k (Function.update x i (x i + t • EuclideanSpace.single σ 1)) u) 0))
  /-- **The flux of the angular momentum** about the point `x i` around the field `u i` is a local field at this point, plus a number `n ρ σ (u i)` times the other fields (Step 27 (a), *paper*). -/
  spin : ∀ ρ σ k (i : Fin (k+1)) (u : Fin (k+1) → V) x, Function.Injective x →
    Tendsto (fun r => fluxOut (fun μ p => ((p - x i) ρ : ℂ) * G (k+2) (Fin.cons p x) (Fin.cons (T μ σ) u) - ((p - x i) σ : ℂ) * G (k+2) (Fin.cons p x) (Fin.cons (T μ ρ) u)) (x i) r) (𝓝[>] 0)
      (𝓝 (G (k+1) x (Function.update u i (S ρ σ (u i))) + n ρ σ (u i) * G k (fun j => x (i.succAbove j)) fun j => u (i.succAbove j)))
  /-- The varied labels have mean value zero. In the paper all fields are centred, so this is clear there; a multiple of the constant field `1` in a label is not varied. With this clause the numbers `n` are zero by the theorem. -/
  mean : ∀ ρ σ v x, G 1 x (fun _ => S ρ σ v) = 0
  /-- **The matrices of the flux are the generators of the action `o.rot`** (Step 17, *paper*). This identification is a separate input: `spin` alone does not say which representation of the rotations the flux gives. In the paper `o.rot` is
  defined by integration of the matrices `S`, and what is to be proved is `RightAngles.rotation` for this action. -/
  generator : ∀ ρ σ, ρ ≠ σ → ∀ A B : ℝ → SL2, A 0 = 1 → B 0 = 1 → (∀ t, A t ∈ {a : SL2 | a.val ∈ unitaryGroup (Fin 2) ℂ} ∧ B t ∈ {b : SL2 | b.val ∈ unitaryGroup (Fin 2) ℂ}) →
    (∀ i j, DifferentiableAt ℝ (fun t => (A t).val i j) 0 ∧ DifferentiableAt ℝ (fun t => (B t).val i j) 0) → (∀ t, Turns (A t) (B t) (planar ρ σ t)) →
    ∀ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => G k x (Function.update u i (o.rot (A t,B t) v))) (G k x (Function.update u i (S ρ σ v))) 0

/-! ## The closed statements -/

/-- **Step 17 from the Ward identity of the stress tensor.** Right angles, positivity, the cone and a stress tensor give all rotations, for all labels. -/
def RotationFromStress : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    RightAngles o G → EuclideanCone o G → StressLaws o G T S n → Euclidean o G

/-- **Steps 19 (b) and 23 (a) without rotations.** The flux of the supercurrent, its algebra and the vacuum energy zero give the Ward identity of the charges and the forward cone, with the right angles only.
This is `overlap_forward_cone_dec26.md`: first words with all points in one hyperplane, then the cone for these, then all words by analytic continuation. No real time occurs. -/
def ConeFromFlux : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) (G : Points V),
    RightAngles o G → TargetLabels o o' j → LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w → FluxLaws o G j δ z y →
      EuclideanCone o G ∧ ∀ α k (u : Fin k → V) x, Function.Injective x → ∑ i, G k x (fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n) = 0

end
end TargetReconstruction
