import TargetReconstruction.Statements.RotationFromStress
import TargetReconstruction.Statements.AverageInputs

/-!
# The cone from the flux with right angles only: a split of `ConeFromFlux`

The argument is that of `overlap_forward_cone_dec26.md`, with two changes. (1) `RightAngles.bound` gives a power of the time for smeared fields only, not for fields at points, so the estimates are for fields that
are smeared in the time on the scale of the time itself. (2) The power is arbitrary; both estimates use that the two time sides together are an odd smooth function (`TimesNode`).

No real time, no rotation beyond the right angles, and none of `Reconstruction`, `ChargeExtension`, `SectorWard`, `WardFromFlux` occurs.

The vacuum clause of `FluxLaws` is used once: in `CurrentSmall.lean` it makes the constant term of `CurrentNode` zero. `CurrentNode` itself needs only `flux`. With `SignNode` it also shows that this term is never
negative, so `UpperFluxLaws` is enough (`RightUpperVacuum`), without the cone.

This file has definitions only.
-/

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Words of fields at points -/

abbrev PWord (V : Type) := List (V × Space)

abbrev axis (μ : Fin 4) : Space := EuclideanSpace.single μ 1

/-- The correlation of a word. -/
def corr (G : Points V) (w : PWord V) : ℂ := G w.length (fun i => (w.get i).2) fun i => (w.get i).1

/-- The reflected word. -/
def refl (o : Ops V) (w : PWord V) : PWord V := (w.map fun e => (o.star e.1, flip e.2)).reverse

def shift (a : Space) (w : PWord V) : PWord V := w.map fun e => (e.1, e.2 + a)

abbrev places (w : PWord V) : List Space := w.map Prod.snd

def Apart (w : PWord V) : Prop := (places w).Nodup

/-- A word that creates a vector: different points at negative times that do not increase from left to right. -/
def Ready (w : PWord V) : Prop := Apart w ∧ (∀ e ∈ w, e.2 3 < 0) ∧ w.Pairwise fun e e' => e'.2 3 ≤ e.2 3

/-- The sum over the fields of a word: `D` acts on one field, and the fields to the left of it get the sign `o.par`. -/
def wardSum (o : Ops V) (G : Points V) (D : V →ₗ[ℂ] V) (w : PWord V) : ℂ :=
  ∑ i : Fin w.length, G w.length (fun n => (w.get n).2) fun n => if n < i then o.par (w.get n).1 else if n = i then D (w.get n).1 else (w.get n).1

/-- One of the four variations. -/
def IsVar (o : Ops V) (δ : Fin 2 → V →ₗ[ℂ] V) (D : V →ₗ[ℂ] V) : Prop := ∃ α, D = δ α ∨ D = o.adjointVariation (δ α)

/-- The Ward identity of all four charges for one word. -/
def Ward (o : Ops V) (G : Points V) (δ : Fin 2 → V →ₗ[ℂ] V) (w : PWord V) : Prop := ∀ D, IsVar o δ D → wardSum o G D w = 0

/-- The labels `d μ v` are the derivatives of the fields: the first clause of `LabelLaws`. -/
def Derives (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) : Prop :=
  ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
    HasDerivAt (fun t : ℝ => G k (Function.update x i (x i + t • axis μ)) (Function.update u i v)) (G k x (Function.update u i (d μ v))) 0

/-! ## The Hilbert space of the words, and the bound far away -/

/-- The Hilbert space of the correlations, with the semigroup of the time. -/
structure Model (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  vec : PWord V → H
  heat : ℝ → H →L[ℂ] H
  vec_vec : ∀ a b, Ready a → Ready b → ⟪vec a, vec b⟫_ℂ = corr G (refl o a ++ b)
  dense : Dense (Submodule.span ℂ (vec '' {w | Ready w}) : Set H)
  heat_zero : heat 0 = 1
  heat_add : ∀ s ≥ 0, ∀ t ≥ 0, heat (s + t) = heat s * heat t
  heat_symm : ∀ t ≥ 0, ∀ x y, ⟪heat t x, y⟫_ℂ = ⟪x, heat t y⟫_ℂ
  heat_norm : ∀ t ≥ 0, ‖heat t‖ ≤ 1
  heat_cont : ∀ x, ContinuousOn (fun t => heat t x) (Set.Ici 0)
  heat_vec : ∀ t ≥ 0, ∀ w, Ready w → heat t (vec w) = vec (shift (-(t • axis 3)) w)
  /-- The derivative of a vector in a common translation of its points: the label changes in one field after the other. -/
  vec_deriv : ∀ μ w, Ready w →
    HasDerivAt (fun t : ℝ => vec (shift (t • axis μ) w)) (∑ i : Fin w.length, vec (w.set i (d μ (w.get i).1, (w.get i).2))) 0

/-- **N1.** Reflection positivity at points, and contraction. -/
def ModelNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V), RightAngles o G → Derives G d → Nonempty (Model o G d)

/-- Two groups of fields at a large distance have bounded correlations. -/
def FarBounded (G : Points V) : Prop :=
  ∀ k l (u : Fin k → V) (v : Fin l → V) (K : Set (Fin k → Space)) (L : Set (Fin l → Space)), IsCompact K → IsCompact L → (∀ x ∈ K, Function.Injective x) → (∀ x ∈ L, Function.Injective x) →
    ∃ C r : ℝ, ∀ x ∈ K, ∀ y ∈ L, ∀ a : Space, r ≤ ‖a‖ → ‖G (k+l) (Fin.append x fun i => y i + a) (Fin.append u v)‖ ≤ C

/-- **N2.** Turn the axis on which the distance is largest into the time, and use the inequality of Schwarz. -/
def FarNode : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), RightAngles o G → FarBounded G

/-! ## The labels -/

/-- Properties of a variation `D` that follow from its definition as a flux. -/
structure VarLaws (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (D : V →ₗ[ℂ] V) : Prop where
  null : ∀ v, IsNull G v → IsNull G (D v)
  odd : ∀ v, IsNull G (o.par (D v) + D (o.par v))
  comm : ∀ μ v, IsNull G (D (d μ v) - d μ (D v))

/-- `D` is the flux of the conserved odd current `J`. -/
structure Flows (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V) : Prop where
  odd : ∀ μ, o.par (J μ) = -J μ
  conserved : IsNull G (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (J μ))
  flux : ∀ k (u : Fin k → V) x, Function.Injective x → ∀ i, Tendsto (fun r => boxFlux G J (x i) r x u) (𝓝[>] 0) (𝓝 (G k x fun n => if n < i then o.par (u n) else if n = i then D (u n) else u n))

/-- **N3.** The supercurrent is odd (the same statement as `Flux.OddNode`, whose proof uses no rotation of the correlations). -/
def OddCurrentNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ), TargetLabels o o' j → ∀ μ α, o.par (j (current z y μ α)) = -j (current z y μ α)

/-- **N4.** -/
def VarNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V),
    RightAngles o G → Derives G d → Flows o G d J D → VarLaws o G d D ∧ VarLaws o G d (o.adjointVariation D)

/-- **N5.** The identity of the adjoint charge is the identity of the charge for the reflected word. -/
def StarNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (D : V →ₗ[ℂ] V), RightAngles o G → Derives G d → VarLaws o G d D →
    ∀ w, Apart w → wardSum o G D (refl o w) = 0 → wardSum o G (o.adjointVariation D) w = 0

/-! ## Smeared words, and the two estimates -/

/-- Words of fields with functions; those of the estimates are smooth with compact support. -/
abbrev FWord (V : Type) := List (V × (Space → ℂ))

def fcorr (G : Points V) (w : FWord V) : ℂ := ∫ x : Fin w.length → Space, (∏ i, (w.get i).2 (x i)) * G w.length x fun i => (w.get i).1

def fmirror (o : Ops V) (w : FWord V) : FWord V := (w.map fun e => (o.star e.1, fun x => conj (e.2 (flip x)))).reverse

def fmove (a : Space) (w : FWord V) : FWord V := w.map fun e => (e.1, fun x => e.2 (x - a))

/-- Smooth functions with compact supports at times of absolute value less than `r`, and the times decrease from left to right. -/
def Slim (r : ℝ) (w : FWord V) : Prop :=
  (∀ e ∈ w, ContDiff ℝ ∞ e.2 ∧ HasCompactSupport e.2 ∧ ∀ x ∈ tsupport e.2, |x 3| < r) ∧ w.Pairwise fun e e' => ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport e'.2, y 3 < x 3

/-- The square of the norm of the sum of the words `U p` before the time zero, plus the same for the adjoint words. `t` is the scale of the smearing and `T ≥ t` the distance of the two sides. -/
def gram (o : Ops V) (G : Points V) {ι : Type} [Fintype ι] (U : ι → FWord V) (T : ℝ) : ℂ :=
  ∑ p, ∑ q, (fcorr G (fmove ((T/2) • axis 3) (fmirror o (U p)) ++ fmove (-((T/2) • axis 3)) (U q)) +
    fcorr G (fmove ((T/2) • axis 3) (U p) ++ fmove (-((T/2) • axis 3)) (fmirror o (U q))))

/-- `B T` for `T ≥ t` has the form `∑ ⟨F_j, e^{-(T-t)H} F_j⟩`. -/
def HeatLike (B : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (X : ℝ → H →L[ℂ] H) (F : Fin 2 → H),
    X 0 = 1 ∧ (∀ s ≥ 0, ∀ s' ≥ 0, X (s + s') = X s * X s') ∧ (∀ s ≥ 0, ‖X s‖ ≤ 1 ∧ ∀ x y, ⟪X s x, y⟫_ℂ = ⟪x, X s y⟫_ℂ) ∧ ∀ T ≥ t, B T = ∑ j, ⟪F j, X (T - t) (F j)⟫_ℂ

/-- **N6.** -/
def HeatNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), RightAngles o G →
    ∀ (ι : Type) [Fintype ι] (U : ι → FWord V) (t : ℝ), 0 < t → (∀ p, Slim (t/4) (U p)) → HeatLike (gram o G U) t

/-- A family `B R t T` is the constant `e R`, plus an odd smooth function of `T` whose derivatives are at most of the order `R^b`, plus an error `R^a t^{-K}`. -/
def OddEstimate (B : ℕ → ℝ → ℝ → ℂ) (e : ℕ → ℂ) (a b : ℤ) : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ O : ℝ → ℂ, ContDiff ℝ ∞ O ∧ (∀ s, O (-s) = -O s) ∧ (∀ s, |s| ≤ 1 → ‖iteratedDeriv k O s‖ ≤ C * (R:ℝ)^b) ∧
    ∀ T, t ≤ T → T ≤ 1 → ‖B R t T - e R - O T‖ ≤ C * (R:ℝ)^a / t^K

/-- The bound for `T = t` that remains: the odd function is replaced by any power of the time. -/
def Small (B : ℕ → ℝ → ℝ → ℂ) (a b : ℤ) : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ R : ℕ, 1 ≤ R → ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖B R t t‖ ≤ C * ((R:ℝ)^a / t^K + (R:ℝ)^b * t^k)

/-- **N7** (abstract). With `X = e^{-tH}` and `p(x) = x ∑_{n<k} ((1-x²)/2)^n = ∑ c_i x^i`: `p(X)/X ≥ 1`, and `∑ c_i i^j = 0` for odd `j < k`, since `p(e^s) = 1/cosh s + O(s^k)`. -/
def TimesNode : Prop :=
  ∀ (B : ℕ → ℝ → ℝ → ℂ) (a b : ℤ), (∀ R t, 1 ≤ R → 0 < t → HeatLike (B R t) t) → OddEstimate B 0 a b → Small B a b

/-- **N8** (abstract). The same numbers with `∑ c_i = 1`: a constant term of the order `R³` is real and not negative. -/
def SignNode : Prop :=
  ∀ (B : ℕ → ℝ → ℝ → ℂ) (m : ℕ → ℝ) (c : ℝ) (n : ℂ), (∀ R t, 1 ≤ R → 0 < t → HeatLike (B R t) t) → 0 < c → (∀ᶠ R : ℕ in atTop, c * (R:ℝ)^3 ≤ m R) →
    OddEstimate B (fun R => m R * n) 1 6 → n.im = 0 ∧ 0 ≤ n.re

/-- A function that is smeared in the time on the scale `t`. -/
def plate (η : ℝ → ℝ) (t : ℝ) (g : (Fin 3 → ℝ) → ℝ) (x : Space) : ℂ := ((t⁻¹ * η (x 3 / t) * g fun i => x i.castSucc : ℝ) : ℂ)

/-- `φ(y/R)`, smeared with `b`. -/
def wide (b φ : (Fin 3 → ℝ) → ℝ) (R : ℕ) (y : Fin 3 → ℝ) : ℝ := ∫ z : Fin 3 → ℝ, b (y - z) * φ ((R:ℝ)⁻¹ • z)

def Bump {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- A bump in the time, in `|s| < 1/4`. -/
def TimeBump (η : ℝ → ℝ) : Prop := Bump η ∧ ∀ s ∈ tsupport η, |s| < 1/4

/-- The current `J₃`, smeared over the ball of radius `R`. -/
def currentWord (J : Fin 4 → V) (η : ℝ → ℝ) (b φ : (Fin 3 → ℝ) → ℝ) (R : ℕ) (t : ℝ) : Unit → FWord V := fun _ => [(J 3, plate η t (wide b φ R))]

/-- `(∫ η)²` times the integral of the square of `wide b φ R`. -/
def mass (η : ℝ → ℝ) (b φ : (Fin 3 → ℝ) → ℝ) (R : ℕ) : ℝ := (∫ s, η s)^2 * ∫ y, wide b φ R y ^ 2

/-- **N9.** The two-point function of the current. Near the origin it is the flux of `J` around `J₃*`, that is the number `G(D J₃*)`; the rest is odd and smooth. -/
def CurrentNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V),
    RightAngles o G → Derives G d → FarBounded G → Flows o G d J D → ∀ η b φ, TimeBump η → Bump b → Bump φ →
      OddEstimate (fun R t => gram o G (currentWord J η b φ R t)) (fun R => mass η b φ R * G 1 0 fun _ => D (o.star (J 3))) 1 6

/-- The labels of an odd word, each of them even or odd. -/
def OddLabels (o : Ops V) {k : ℕ} (u : Fin k → V) : Prop := ∃ ε : Fin k → ℂ, (∀ i, (ε i = 1 ∨ ε i = -1) ∧ o.par (u i) = ε i • u i) ∧ ∏ i, ε i = -1

/-- The profiles of a thin word: the times decrease from left to right, and the supports in space are disjoint. -/
def Profiles {k : ℕ} (η : Fin k → ℝ → ℝ) (g : Fin k → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ i, TimeBump (η i) ∧ Bump (g i)) ∧ (∀ i j, i < j → ∀ s ∈ tsupport (η i), ∀ s' ∈ tsupport (η j), s' < s) ∧ ∀ i j, i ≠ j → Disjoint (tsupport (g i)) (tsupport (g j))

/-- A thin word, moved in space by the points `p` of a lattice. -/
def thinWord {k : ℕ} (u : Fin k → V) (η : Fin k → ℝ → ℝ) (g : Fin k → (Fin 3 → ℝ) → ℝ) (R : ℕ) (t : ℝ) (p : Fin 3 → Fin R) : FWord V :=
  List.ofFn fun i => (u i, plate (η i) t fun y => g i fun l => y l - (p l : ℕ))

/-- **N10.** The square of the norm of the mean of the `R³` translates of an odd thin word. The pairs of translates near each other are `R³` of `R⁶`; for the others the two sides together are odd and smooth. -/
def WordNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V), RightAngles o G → Derives G d → FarBounded G →
    ∀ k (u : Fin k → V) η g, OddLabels o u → Profiles η g → OddEstimate (fun R t T => ((R:ℂ)^6)⁻¹ * gram o G (thinWord u η g R t) T) 0 (-3) 0

/-! ## Thin words -/

/-- **N11.** The Ward identity for words at the time zero: the flux through two plates at the distance `t = R^{-ε}`, and the inequality of Schwarz with the two bounds. The side faces are odd and smooth in the time. -/
def ThinNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (J : Fin 4 → V) (D : V →ₗ[ℂ] V),
    RightAngles o G → Derives G d → FarBounded G → Flows o G d J D → VarLaws o G d D →
      (∀ η b φ, TimeBump η → Bump b → Bump φ → Small (fun R t => gram o G (currentWord J η b φ R t)) 1 6) →
      (∀ k (u : Fin k → V) η g, OddLabels o u → Profiles η g → Small (fun R t T => ((R:ℂ)^6)⁻¹ * gram o G (thinWord u η g R t) T) (-3) 0) →
        ∀ w, Apart w → (∀ e ∈ w, e.2 3 = 0) → wardSum o G D w = 0

/-- **N12.** The right angles map the four hyperplanes to each other, and the variations to combinations of each other. -/
def TurnNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (G : Points V),
    RightAngles o G → TargetLabels o o' j → FluxLaws o G j δ z y → (∀ α w, Apart w → (∀ e ∈ w, e.2 3 = 0) → wardSum o G (δ α) w = 0) →
      ∀ (μ : Fin 4) (c : ℝ) α w, Apart w → (∀ e ∈ w, e.2 μ = c) → wardSum o G (δ α) w = 0

/-! ## The cone from the algebra, and analyticity -/

/-- A class of words is given by the lists of their points; the labels are free. -/
def InClass (X : Set (List Space)) (w : PWord V) : Prop := Ready w ∧ places w ∈ X

/-- The class is closed under translations into the past. -/
def Past (X : Set (List Space)) : Prop := ∀ l ∈ X, ∀ t ≥ (0:ℝ), l.map (fun x => x + -(t • axis 3)) ∈ X

/-- The cone for the vectors of a class. -/
def ConeOn (o : Ops V) (G : Points V) (X : Set (List Space)) : Prop :=
  ∀ n (c : Fin n → ℂ) (w : Fin n → PWord V), (∀ i, InClass X (w i)) →
    0 ≤ (∑ μ, iteratedDeriv 2 (fun t : ℝ => ∑ i, ∑ j, conj (c i) * c j * corr G (refl o (w i) ++ shift (t • axis μ) (w j))) 0).re

/-- **N13** (abstract). Commuting symmetric operators on a space with a scalar product, not complete. `H + n·P ≥ 0` for all unit vectors `n` gives `P² ≤ H²`. The semigroup is used in place of the spectral theorem. -/
def ConeAlgebraNode : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (h : E →ₗ[ℂ] E) (p : Fin 3 → E →ₗ[ℂ] E) (heat : ℝ → E →ₗ[ℂ] E),
    (∀ x y, ⟪h x, y⟫_ℂ = ⟪x, h y⟫_ℂ) → (∀ i x y, ⟪p i x, y⟫_ℂ = ⟪x, p i y⟫_ℂ) → (∀ i, Commute h (p i)) → (∀ i j, Commute (p i) (p j)) →
    heat 0 = 1 → (∀ s ≥ 0, ∀ t ≥ 0, heat (s + t) = heat s * heat t) → (∀ s ≥ 0, Commute (heat s) h ∧ ∀ i, Commute (heat s) (p i)) →
    (∀ s ≥ 0, ∀ x, ‖heat s x‖ ≤ ‖x‖) → (∀ s ≥ 0, ∀ x y, ⟪heat s x, y⟫_ℂ = ⟪x, heat s y⟫_ℂ) →
    (∀ x, ∀ s ≥ 0, HasDerivWithinAt (fun t => heat t x) (-(h (heat s x))) (Set.Ici s) s) →
    (∀ n : Fin 3 → ℝ, ∑ i, n i ^ 2 = 1 → ∀ x, 0 ≤ (⟪x, h x + ∑ i, (n i : ℂ) • p i x⟫_ℂ).re) →
      ∀ x, ∑ i, ‖p i x‖ ^ 2 ≤ ‖h x‖ ^ 2

/-- **N14.** The charges as operators on the vectors of a class; their algebra gives `H + n·P ≥ 0`. -/
def ClassConeNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) (G : Points V),
    RightAngles o G → LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w → (∀ D, IsVar o δ D → VarLaws o G d D) → Nonempty (Model o G d) →
      ∀ X, Past X → (∀ a b : PWord V, InClass X a → InClass X b → Ward o G δ (refl o a ++ b)) → ConeOn o G X

/-- A translation in space of one half of the word is analytic. -/
def AnalyticOn (o : Ops V) (G : Points V) (X : Set (List Space)) : Prop :=
  ∀ a b : PWord V, Ready a → Ready b → places a ∈ X ∨ places b ∈ X → ∀ μ, μ ≠ 3 → AnalyticOnNhd ℝ (fun s : ℝ => corr G (refl o a ++ shift (s • axis μ) b)) Set.univ

/-- **N15.** `‖P^j F‖ ≤ ‖H^j F‖`, and the derivatives of `⟨F, e^{-tH} F⟩` are at most `j! (c/t)^j`. -/
def AnalyticNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V), RightAngles o G → Derives G d → Nonempty (Model o G d) →
    ∀ X, Past X → ConeOn o G X → AnalyticOn o G X

/-! ## All words -/

/-- Points with the coordinate `c` on the axis `μ`. -/
def Flat (μ : Fin 4) (c : ℝ) : Set (List Space) := {l | ∀ x ∈ l, x μ = c}

def Short (m : ℕ) : Set (List Space) := {l | l.length ≤ m}

/-- **N16.** The step of the induction, for words at different times. The sum is a function of the differences of neighbours on the axis `0`. It vanishes at zero with all derivatives, and it is analytic in one difference after the other; the
one in the middle of `2m+2` fields comes first. -/
def StepNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V), RightAngles o G → Derives G d → (∀ D, IsVar o δ D → VarLaws o G d D) →
    (∀ c w, Apart w → places w ∈ Flat 0 c → Ward o G δ w) → (∀ c, AnalyticOn o G (Flat 0 c)) → ∀ m, AnalyticOn o G (Short m) →
      ∀ w : PWord V, w.length ≤ 2*m+2 → (w.Pairwise fun e e' => e'.2 3 < e.2 3) → Ward o G δ w

/-- **N17.** From different times in the right order to all words, by statistics and continuity. -/
def OrderNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : Fin 4 → V →ₗ[ℂ] V) (D : V →ₗ[ℂ] V), RightAngles o G → VarLaws o G d D →
    ∀ n, (∀ w : PWord V, w.length = n → (w.Pairwise fun e e' => e'.2 3 < e.2 3) → wardSum o G D w = 0) → ∀ w : PWord V, w.length = n → Apart w → wardSum o G D w = 0

/-- **N18.** From points to smeared words: the integral of a positive kernel is positive. -/
def SmearConeNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), RightAngles o G → ConeOn o G Set.univ → EuclideanCone o G

/-! ## An additional statement -/

/-- `UpperVacuum` with the right angles only. -/
def RightUpperVacuum : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ),
    RightAngles o G → TargetLabels o o' j → LabelLaws G j d δ δstar z y w → UpperFluxLaws o G j δ z y → FluxLaws o G j δ z y

/-- **N19.** For one bump `mass` is at least `c R³` for large `R`, with `c > 0`. -/
def MassNode : Prop := ∃ η b φ, TimeBump η ∧ Bump b ∧ Bump φ ∧ ∃ c > 0, ∀ᶠ R : ℕ in atTop, c * (R:ℝ)^3 ≤ mass η b φ R

/-- **N20.** `wide b φ R` is a bump. -/
def WideNode : Prop := ∀ b φ, Bump b → Bump φ → ∀ R : ℕ, 1 ≤ R → Bump (wide b φ R)

end
end TargetReconstruction.Cone
