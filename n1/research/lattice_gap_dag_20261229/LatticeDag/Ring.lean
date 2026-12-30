import LatticeGap.Xi.Nodes
import WardLib.Sl2Highest
import Map.CurlFromLine

/-!
# Curl, rotations on the cohomology, expansion, ring

The four nodes `Curl`, `RotationsOnCohomology`, `Expansion`, `Ring` from leaves. Every leaf speaks about the
limit theories `(P.limit s).T` of the programme, with vacuum energy zero. Proved here is only the algebra
that leads from the leaves to the nodes.

`OA` is `n1/research/overlap_adjoint_20261205`. All notes used here are for gluino mass zero. If the
trajectory has a residual mass, the comparison of the two masses (the leaf `MassComparison` of the uniform
bounds) is needed in addition. Dimensions are counted in halves. `δb 0` is `Q̄_-`, the `q` of the notes, and `δb 1` is `Q̄_+`.
-/

noncomputable section

open scoped ComplexConjugate SchwartzMap InnerProductSpace Topology
open Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi

namespace LatticeDag.Ring

/-! ## Leaves -/

/-- The dotted charges on labels: they anticommute, commute with derivatives and are spinors. The derivative
is a bispinor. -/
structure LabelRules (T : Theory) : Prop where
  anti : ∀ α β V, T.δb α (T.δb β V) + T.δb β (T.δb α V) = 0
  comm : ∀ α μ V, T.δb α (T.der μ V) = T.der μ (T.δb α V)
  rot_dd : ∀ (A B : SL2) α α' V, T.rot (A, B) (T.dd α α' V) =
    ∑ β, ∑ β', ((A⁻¹).1 α β * (B⁻¹).1 α' β') • T.dd β β' (T.rot (A, B) V)
  rot_δb : ∀ (A B : SL2) α V, T.rot (A, B) (T.δb α V) = ∑ β, (B⁻¹).1 α β • T.δb β (T.rot (A, B) V)

variable (P : Programme)

/-- **Inner node, not a leaf.** The algebra of the charges and rotations on labels. It follows from `ChargeScale`, `LabelAlgebra` and
`ChargeSpin` of `Charges.lean` by `labelRules`; `Root.lean` applies it.
Source: [OA Schedule symmetry, Theorem 2 (b), (c), (4), (5)]. Owner: nobody.
Closest theorems: `GoT.Proof.LabelAlgebra` and `GoT.Proof.RotationCovariance` (merged). They assume `SYM T`, of which
the proofs use mainly `field_injective`. -/
def LabelAlgebra : Prop := ∀ s, EnergyZero (P.limit s).T → LabelRules (P.limit s).T

/-- Fixed by the raising rotations of the dotted index. -/
def Highest (T : Theory) (V : T.L) : Prop := ∀ t : ℂ, T.rot (1, Sl2.up t) V = V

/-- **Leaf.** Two entries of the table of spins. The type `(0,1)` occurs at most once up to dimension four. There is a
highest vector `χ` of type `(0,3/2)` in dimension `7/2` with `Q̄_+ χ ≠ 0` (in the free limit
`tr λ̄₊ F̄₊₊` and `tr F̄₊₊ F̄₊₊`).
Source: [OA Curl identity §1, proof of (c); OA Schedule symmetry, Theorem 3 (a), (c); the checker of Curl].
Owner: nobody. Closest theorem: the fields `mult`, `first`, `top` of `CurlLine` in `CommonRing.CurlLine`
(merged), which are assumed there. -/
def SpinTable : Prop := ∀ s, EnergyZero (P.limit s).T → FieldInjective (P.limit s).T →
  (∃ E₀ : (P.limit s).T.L, ∀ E ∈ (P.limit s).T.dim 8, (P.limit s).T.LeftScalar 2 E → Highest _ E →
    ∃ c : ℂ, E = c • E₀) ∧
  ∃ χ ∈ (P.limit s).T.dim 7, (P.limit s).T.LeftScalar 3 χ ∧ Highest _ χ ∧ (P.limit s).T.δb 1 χ ≠ 0

/-- **Leaf.** `Q̄_- B ≠ 0` for each left scalar `B ≠ 0` of dimension four and right weight two. This is the
analytic part of the curl identity (two thin fields, a shell around `φ`). It uses that the anomaly is not zero.
Source: [OA Curl identity, Theorem 1 (a), (b), §§2-5]. Owner: nobody.
Closest theorem: `ThinShell`, `ThinSignal`, `ThinScale` of `CommonRing` (merged). There the detector, the change of
frame and the nonzero coefficient are assumptions. -/
def SquareNotClosed : Prop := ∀ s, EnergyZero (P.limit s).T → FieldInjective (P.limit s).T → LabelRules (P.limit s).T →
  Multiplet (P.limit s).T → Anomaly (P.limit s).T →
  ∀ B ∈ (P.limit s).T.dim 8, (P.limit s).T.LeftScalar 4 B → B ≠ 0 → (P.limit s).T.δb 0 B ≠ 0

/-- **Leaf.** The infinitesimal left rotations of a closed label are exact, with a primitive one half lower in
dimension. `up` and `lo` are the two one-parameter groups that generate `SL(2)`.
`CurlExact` does not say that the curl is not zero (`B = 0` is allowed), but the proof in the notes starts from `q B_* ≠ 0`. So a proof for the fields of the notes
needs `Anomaly` and `curl ≠ 0` too.
Source: [OA Chiral ring relation, Theorem 1 (a), §§2-4]. The proof uses the curl identity, therefore the premise.
Owner: nobody. Closest theorem: `XuGap.RotationCollision.RotationShell.point_rotation` (merged). It assumes the shell
with its Ward identities and remainder as data. Missing is this shell for the fields of `(P.limit s).T`. -/
def InfinitesimalExact : Prop := ∀ s, EnergyZero (P.limit s).T → FieldInjective (P.limit s).T → CurlExact (P.limit s).T →
  ∀ u : ℂ → SL2, u = Sl2.up ∨ u = Sl2.lo →
    ∀ n, ∀ V ∈ (P.limit s).T.dim (n + 1), (P.limit s).T.δb 0 V = 0 →
      ∃ W ∈ (P.limit s).T.dim n, ∀ ℓ : (P.limit s).T.L →ₗ[ℂ] ℂ,
        HasDerivAt (fun t : ℂ => ℓ ((P.limit s).T.rot (u t, 1) V)) (ℓ ((P.limit s).T.δb 0 W)) 0

/-- The correlation functions of `T` on words with separated supports, in any order of the times. The first
clause fixes `ω` for ordered times, the other two for all others. -/
structure Separated (T : Theory) (ω : Word T.L → ℂ) : Prop where
  of : EuclideanOf T ω
  rules : Rules T SepA ω
  rotate : ∀ (A B : SL2), A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ l l' : Word T.L,
    List.Forall₂ (fun p q => q.1 = T.rot (A, B) p.1 ∧
      ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → q.2 x' = p.2 x) l l' →
    SepA (tests l) → ω l' = ω l

/-- Coefficients of a short-distance expansion. These are the clauses of `ShortDistance` without the remainder. -/
structure Kernel (T : Theory) (n m : ℕ) where
  order : ℕ
  c : E4 → E4 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ
  D : E4 → E4 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L
  D_mem : ∀ x y, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, D x y V W ∈ T.dim order
  r₀ : ℝ → ℝ
  r₀_pos : ∀ κ, 0 < r₀ κ
  growth : ∀ κ, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ (C : ℝ) (K : ℕ),
    ∀ x y, (x, y) ∈ Shape κ (r₀ κ) →
      ‖c x y V W‖ ≤ C / dist x y ^ K ∧ ‖ℓ (D x y V W)‖ ≤ C / dist x y ^ K
  continuous : ∀ κ, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∀ ℓ : T.L →ₗ[ℂ] ℂ,
    ContinuousOn (fun p : E4 × E4 => c p.1 p.2 V W) (Shape κ (r₀ κ)) ∧
    ContinuousOn (fun p : E4 × E4 => ℓ (D p.1 p.2 V W)) (Shape κ (r₀ κ))
  covariant : ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ x y x' y',
    euc x' = A.1 * euc x * B.1ᵀ → euc y' = A.1 * euc y * B.1ᵀ →
    ∀ V ∈ T.dim n, ∀ W ∈ T.dim m,
      c x' y' (T.rot (A, B) V) (T.rot (A, B) W) = c x y V W ∧
      D x' y' (T.rot (A, B) V) (T.rot (A, B) W) = T.rot (A, B) (D x y V W)

/-- The expansion holds beside all separated words. Point fields are limits of shrinking densities. -/
def Kernel.Euclidean {T : Theory} {n m : ℕ} (K : Kernel T n m) (ω : Word T.L → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∀ (κ : ℝ) (l : Word T.L), SepA (tests l) →
    (∀ f ∈ tests l, (0 : E4) ∉ tsupport f) →
    ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x y, (x, y) ∈ Shape κ ρ → ∀ f g e : ℕ → Test,
      ShrinksTo x f → ShrinksTo y g → ShrinksTo 0 e → ∀ s > 0, ∀ᶠ j in atTop,
        ‖ω ((V, f j) :: (W, g j) :: l) - K.c x y V W * ω l - ω ((K.D x y V W, e j) :: l)‖ ≤
          C * dist x y ^ δ + s

/-- `b w v = ⟨w, φ_V(0) v⟩` on smooth vectors. -/
def IsPoint (T : Theory) (V : T.L) (b : T.U.smooth → T.U.smooth → ℂ) : Prop :=
  ∀ e : ℕ → Test, ShrinksTo 0 e → ∀ v w : T.U.smooth,
    Tendsto (fun j => ⟪(w : T.H), (T.field V (e j) v : T.H)⟫_ℂ) atTop (𝓝 (b w v))

/-- `B w v = ⟨w, φ_V(x) φ_W(y) v⟩` on smooth vectors. -/
def IsPair (T : Theory) (V W : T.L) (x y : E4) (B : T.U.smooth → T.U.smooth → ℂ) : Prop :=
  ∀ f g : ℕ → Test, ShrinksTo x f → ShrinksTo y g → ∀ v w : T.U.smooth,
    Tendsto (fun j => ⟪(w : T.H), (T.field V (f j) (T.field W (g j) v) : T.H)⟫_ℂ) atTop (𝓝 (B w v))

/-- The remainder of the expansion at time zero is small between powers of `1 + H`. -/
def Kernel.Energy {T : Theory} {n m : ℕ} (K : Kernel T n m) : Prop :=
  ∃ (weight : ℕ) (δ : ℝ) (r : ℝ → ℝ), 0 < δ ∧ (∀ κ, 0 < r κ) ∧
    ∀ κ, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ (r κ) → x 0 = 0 → y 0 = 0 →
      ∀ B b, IsPair T V W x y B → IsPoint T (K.D x y V W) b → ∀ v w : T.U.smooth,
        ‖B w v - K.c x y V W * ⟪(w : T.H), (v : T.H)⟫_ℂ - b w v‖ ≤
          C * dist x y ^ δ * ‖(T.U.energy weight w : T.H)‖ * ‖(T.U.energy weight v : T.H)‖

/-- **Leaf.** The product of two fields at short Euclidean distance is a number plus one field, beside all
separated words and in energy norm on the time-zero plane, with covariant and continuous coefficients. For each order `q/2` in the parity of the pair
there is such a kernel, if `q/2 + 1` is larger than the sum of the two dimensions. The bound in energy norm belongs to
this kernel: the note proves it from the lattice bounds. It does not follow from the smallness beside each single word
(a direct sum of free theories with growing masses has the second and not the first; argument by hand).
Source: [OA Schedule expansion, Theorem 1 (2), (26), Proposition 3; OA Energy norm, Theorem 2 (4), (5), (6), for every order, and (20) for the covariance; OA Schedule
symmetry (4) and OA Schedule operators, Lemma 2 (b) for `ω`]. Owner: nobody.
Closest theorem: `ShortExpansion`, `WindowExpansion` of `CommonRing` (merged). They start from an assumed expansion
at points and have no covariance. -/
def EuclideanExpansion : Prop := ∀ s, EnergyZero (P.limit s).T →
  ∃ ω : Word (P.limit s).T.L → ℂ, Separated _ ω ∧
    ∀ n m q, Even (n + m + q) → n + m < q + 2 → ∃ K : Kernel (P.limit s).T n m, K.order = q ∧ K.Euclidean ω ∧ K.Energy

/-- **Not a leaf**, proved in `PointProducts.lean` from two leaves about an arbitrary theory. The field at a point and the product of
two fields at two points of time zero exist as limits of densities that shrink in space **and real time**, between
all smooth vectors.
Source of the first clause: [OA Schedule operators, Lemma 2 (a), Theorem 1]. The notes have the second clause only for Euclidean
vectors [OA Schedule operators §6 (b)] and at equal times [OA Energy norm (6)]. -/
def PointProducts : Prop := ∀ s, EnergyZero (P.limit s).T →
  (∀ V, ∃ b, IsPoint (P.limit s).T V b) ∧
  ∀ V W x y, x ≠ y → x 0 = 0 → y 0 = 0 → ∃ B, IsPair (P.limit s).T V W x y B

/-- The two-point function of `φ` at Euclidean points is the constant `ξ`. -/
def TwoPoint (T : Theory) (ξ : ℂ) : Prop :=
  ∃ G, Continues T ![T.φ, T.φ] G ∧ ∀ x y : E4, x 0 < y 0 → G (euclid ![x, y]) = ξ

/-- **Not a leaf**, proved in `PairConstant.lean`. The two-point function of `φ` is constant: the derivatives of `φ` are variations and
`φ` is closed. Source: [OA Chiral ring relation §6, "The number"; OA Curl identity (2); OA Schedule symmetry (3)]. -/
def PairConstant : Prop := ∀ s, EnergyZero (P.limit s).T → ∃ ξ, TwoPoint (P.limit s).T ξ

/-- The chiral charge modulo four, `ch = i^charge`, as a symmetry of the vacuum expectation values. -/
structure ChargeSymmetry (T : Theory) (ch : Module.End ℂ T.L) : Prop where
  order : ch ^ 4 = 1
  invariant : ∀ l : List (T.L × Test), (∀ p ∈ l, HasCompactSupport p.2) →
    vev T (l.map fun p => (ch p.1, p.2)) = vev T l
  dim : ∀ n, ∀ V ∈ T.dim n, ch V ∈ T.dim n
  rot : ∀ g V, ch (T.rot g V) = T.rot g (ch V)
  φ : ch T.φ = -T.φ
  δb : ∀ α V, ch (T.δb α V) = I • T.δb α (ch V)

/-- Neutral scalars of dimension at most six. -/
def neutral (T : Theory) (ch : Module.End ℂ T.L) : Submodule ℂ T.L where
  carrier := {V | V ∈ T.dim 12 ∧ (∀ g, T.rot g V = V) ∧ ch V = V}
  add_mem' := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ =>
    ⟨add_mem a a', fun g => by rw [map_add, b, b'], by rw [map_add, c, c']⟩
  zero_mem' := ⟨zero_mem _, fun g => map_zero _, map_zero _⟩
  smul_mem' := fun k _ ⟨a, b, c⟩ =>
    ⟨Submodule.smul_mem _ k a, fun g => by rw [map_smul, b], by rw [map_smul, c]⟩

/-- **Leaf.** There is a charge modulo four, and a neutral scalar of dimension at most six that is closed under
`Q̄_-` is a variation. The primitive is a left scalar of right weight one half.
Source: [OA Schedule charge equivariance §4; OA Chiral ring relation, Theorem 1 (b), §5, and Theorem 2 for the sector
of the primitive]. The proof uses the curl identity. Owner: nobody.
As for `InfinitesimalExact`, a proof needs `Anomaly` and `curl ≠ 0` too: `CurlExact` allows `B = 0`.
Closest theorem: `NeutralShell.exactness` of `CommonRing` (merged). Its ranks and coefficients are assumptions.
`Xi.ChargeFour` has the same statement for the Euclidean functional, without the sector of the primitive. -/
def NeutralExact : Prop := ∀ s, EnergyZero (P.limit s).T → FieldInjective (P.limit s).T → CurlExact (P.limit s).T →
  ∃ ch, ChargeSymmetry (P.limit s).T ch ∧ ∀ V ∈ neutral _ ch, (P.limit s).T.δb 0 V = 0 →
    ∃ Y ∈ (P.limit s).T.dim 11, (P.limit s).T.LeftScalar 1 Y ∧ V = (P.limit s).T.δb 0 Y

/-- **Not a leaf**, proved in `Neutral/Root.lean` from `EuclideanExpansion` at the order six. The expansion of two fields of dimension three to the order six, for the pair `φφ`. The number is the
two-point function. The invariant part `A` of the coefficient is a neutral scalar with a power bound. (For distances
beyond the radius of the expansion take `D = 0`.)
Source: [OA Chiral ring relation §6, "The expansion"; OA Schedule expansion, Theorem 1 with order 6; OA Energy norm (5),
(20); OA Schedule symmetry (4); OA Schedule charge equivariance §4]. -/
def NeutralExpansion : Prop := ∀ s, EnergyZero (P.limit s).T → ∀ ch, ChargeSymmetry (P.limit s).T ch →
  ∃ S : (P.limit s).T.ShortDistance 6 6,
    (∀ G, Continues (P.limit s).T ![(P.limit s).T.φ, (P.limit s).T.φ] G → ∀ x y : E4, x 0 < y 0 →
      S.c x y (P.limit s).T.φ (P.limit s).T.φ = G (euclid ![x, y])) ∧
    ∃ (A : ℝ → (P.limit s).T.L) (K : ℕ), (∀ t, A t ∈ neutral _ ch) ∧
      (∀ t, 0 < t → S.D (pair t) (-pair t) (P.limit s).T.φ (P.limit s).T.φ - A t ∈ (P.limit s).T.nonscalar) ∧
      ∀ ℓ : (P.limit s).T.L →ₗ[ℂ] ℂ, ∃ C, ∀ t, 0 < t → t ≤ 1 → ‖ℓ (A t)‖ ≤ C / t ^ K

/-- **Leaf about an arbitrary theory.** The invariant part of the coefficient of `φφ` is closed under `Q̄_-` up to a power of the distance,
because `φ` is closed. This holds for each expansion if a label with zero field is zero (`FieldInjective`, the
leaf `MixtureInjective` of `Charges.lean`). Without this premise the coefficients could contain any amount of such a label.
Source: [OA Chiral ring relation §6, "Variation"; OA Schedule symmetry (3)]. Owner: nobody.
Closest theorem: `GoT.Proof.ExpansionCompatible` (merged): the product rule for coefficients, under `SYM T` and without
the average over rotations. -/
def AverageClosed : Prop := ∀ T : Theory, LabelSpaces T → LabelRotations T → LabelCharges T → LabelRules T →
  Fields T → Relativity T → Charges T → Multiplet T → FieldInjective T →
  ∀ (S : T.ShortDistance 6 6) (A : ℝ → T.L), (∀ t g, T.rot g (A t) = A t) →
    (∀ t, 0 < t → S.D (pair t) (-pair t) T.φ T.φ - A t ∈ T.nonscalar) →
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ t, 0 < t → t ≤ r →
      ‖ℓ (T.δb 0 (A t))‖ ≤ C * t ^ δ

/-- The rules follow from the supersymmetry algebra on labels and from the spin of the charges. -/
theorem labelRules {T : Theory} (a0 : T.a ≠ 0)
    (anti : ∀ α β V, T.δb α (T.δb β V) + T.δb β (T.δb α V) = 0)
    (mixed : ∀ α α' V, T.δ α (T.δb α' V) + T.δb α' (T.δ α V) = (T.a : ℂ) • T.dd α α' V)
    (comm : ∀ α μ V, T.δb α (T.der μ V) = T.der μ (T.δb α V))
    (spin : ∀ (A B : SL2) α V, T.rot (A, B) (T.δ α V) = ∑ β, (A⁻¹).1 α β • T.δ β (T.rot (A, B) V))
    (spinb : ∀ (A B : SL2) α V, T.rot (A, B) (T.δb α V) = ∑ β, (B⁻¹).1 α β • T.δb β (T.rot (A, B) V)) :
    LabelRules T := by
  refine ⟨anti, comm, fun A B α α' V => ?_, spinb⟩
  have c : (T.a : ℂ) ≠ 0 := by exact_mod_cast a0
  refine smul_right_injective _ c ?_
  simp only
  rw [← map_smul, ← mixed, map_add, spin, spinb]
  simp only [spin, spinb, Finset.smul_sum, map_sum, map_smul, smul_smul, Fin.sum_univ_two, map_add]
  have m (β β') := mixed β β' (T.rot (A, B) V)
  linear_combination (norm := module) ((A⁻¹).1 α 0 * (B⁻¹).1 α' 0) • m 0 0 +
    ((A⁻¹).1 α 0 * (B⁻¹).1 α' 1) • m 0 1 + ((A⁻¹).1 α 1 * (B⁻¹).1 α' 0) • m 1 0 +
    ((A⁻¹).1 α 1 * (B⁻¹).1 α' 1) • m 1 1

/-! ## Curl -/

section Curl
variable {T : Theory}

/-- Rotations of the dotted index. -/
def right (T : Theory) : SL2 →* Module.End ℂ T.L := T.rot.comp (MonoidHom.inr SL2 SL2)

theorem right_apply (D : SL2) (V : T.L) : right T D V = T.rot (1, D) V := rfl

theorem right_poly (h : LabelRotations T) : Sl2.Poly (right T) := by
  intro v ℓ
  obtain ⟨p, hp⟩ := h.rot_poly v ℓ
  refine ⟨MvPolynomial.bind₁ (fun i : Bool × Fin 2 × Fin 2 =>
    if i.1 then MvPolynomial.C ((1 : SL2).1 i.2.1 i.2.2) else MvPolynomial.X i.2) p, fun D => ?_⟩
  rw [right_apply, hp]
  change _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _
  rw [MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval₂ _ _ p = MvPolynomial.eval₂ _ _ p
  congr 1
  funext i
  obtain ⟨b, i, j⟩ := i
  cases b <;> simp

theorem weight_iff {n : ℕ} {V : T.L} (h : ∀ z : ℂˣ, T.rot (1, Sl2.dg z) V = (z : ℂ) ^ n • V) (z : ℂ) (D : SL2)
    (hD : D.1 = !![z, 0; 0, z⁻¹]) : T.rot (1, D) V = z ^ n • V := by
  have z0 : z ≠ 0 := fun h => by have := D.2; rw [hD, h] at this; simp at this
  have : D = Sl2.dg (Units.mk0 z z0) := Subtype.ext (by rw [hD]; simp [Sl2.dg])
  rw [this, h]; rfl

theorem inv_dg (z : ℂˣ) : ((Sl2.dg z)⁻¹).1 = !![((z⁻¹ : ℂˣ) : ℂ), 0; 0, (z : ℂ)] := by
  rw [Matrix.SpecialLinearGroup.coe_inv]; simp [Sl2.dg, Matrix.adjugate_fin_two]
theorem inv_up (t : ℂ) : ((Sl2.up t)⁻¹).1 = !![1, -t; 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv]; simp [Sl2.up, Matrix.adjugate_fin_two]

/-- The vector of weight one of a spin `3/2`. -/
theorem descend (sp : LabelSpaces T) (ro : LabelRotations T) {χ : T.L} (hd : χ ∈ T.dim 7)
    (hs : T.LeftScalar 3 χ) (hh : Highest T χ) :
    ∃ X ∈ T.dim 7, (∀ A, T.rot (A, 1) X = X) ∧ (∀ z : ℂˣ, T.rot (1, Sl2.dg z) X = (z : ℂ) • X) ∧
      ∀ t, T.rot (1, Sl2.up t) X = X + (3 * t) • χ := by
  haveI := sp.dim_finite 7
  have hw : Sl2.Hw (right T) 3 χ := ⟨hh, fun z => by
    rw [right_apply, hs.2 (z : ℂ) (Sl2.dg z) (by simp [Sl2.dg])]; simp [← zpow_natCast]⟩
  obtain ⟨X, hX, e⟩ := Sl2.highest_orbit (right_poly ro) (W := T.dim 7) (fun A v hv => ro.rot_dim _ _ v hv) hd hw
  have x0 := Sl2.orbit_zero e
  refine ⟨X 1, hX 1, fun A => ?_, fun z => ?_, fun t => ?_⟩
  · have comm (D : SL2) : T.rot (A, 1) (right T D χ) = right T D χ := by
      have : ((A, 1) : SL2 × SL2) * (1, D) = (1, D) * (A, 1) := by ext <;> simp
      rw [right_apply, ← Module.End.mul_apply, ← map_mul, this, map_mul, Module.End.mul_apply, hs.1]
    rw [← sub_eq_zero]
    refine Sl2.power_zero (Y := fun i => T.rot (A, 1) (X i) - X i) (fun D => ?_) 1
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← e D, ← comm D, e D, map_sum]
    simp only [map_smul, sub_self]
  · have := Sl2.orbit_weight e z 1
    rw [right_apply] at this
    rw [this]; norm_num
  · have key := Sl2.power_zero (V := T.L) (m := 3) (Y := ![right T (Sl2.up t) (X 0) - X 0,
        right T (Sl2.up t) (X 1) - (X 1 + (3 * t) • X 0),
        right T (Sl2.up t) (X 2) - (X 2 + (2 * t) • X 1 + (3 * t ^ 2) • X 0),
        right T (Sl2.up t) (X 3) - (X 3 + t • X 2 + t ^ 2 • X 1 + t ^ 3 • X 0)]) (fun A => ?_) 1
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at key
      rw [sub_eq_zero, right_apply, x0] at key
      exact key
    · have a : right T (Sl2.up t * A) χ = right T (Sl2.up t) (right T A χ) := by rw [map_mul]; rfl
      rw [e, e A, map_sum] at a
      simp [Fin.sum_univ_succ, XuGap.spinPower, Sl2.up, Matrix.mul_apply] at a
      simp [Fin.sum_univ_succ, XuGap.spinPower, Sl2.up]
      linear_combination (norm := module) (-1 : ℂ) • a

/-- The curl of the axial current is a highest vector of type `(0,1)`. -/
theorem axial_type (sp : LabelSpaces T) (lr : LabelRules T) (m : Multiplet T) :
    U13curl.axialCurl T ∈ T.dim 8 ∧ T.LeftScalar 2 (U13curl.axialCurl T) ∧ Highest T (U13curl.axialCurl T) := by
  have bd (α β) : T.bi T.R α β ∈ T.dim 6 :=
    Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (m.R_dim μ)
  have dd (α β V) (h : V ∈ T.dim 6) : T.dd α β V ∈ T.dim 8 := by
    simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (sp.der_dim μ 6 V h)
  refine ⟨sub_mem (dd _ _ _ (bd _ _)) (dd _ _ _ (bd _ _)), ⟨fun A => ?_, weight_iff fun z => ?_⟩, fun t => ?_⟩
  · have d : (A⁻¹).1 0 0 * (A⁻¹).1 1 1 - (A⁻¹).1 0 1 * (A⁻¹).1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact (A⁻¹).2
    simp only [U13curl.axialCurl, map_sub, lr.rot_dd, m.R_vector, Fin.sum_univ_two, inv_one,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one' (Fin 2)),
      Matrix.one_apply_ne (one_ne_zero' (Fin 2)), mul_zero, mul_one, zero_smul, add_zero, zero_add, map_add, map_smul]
    generalize (A⁻¹).1 0 0 = a at *
    generalize (A⁻¹).1 0 1 = b at *
    generalize (A⁻¹).1 1 0 = c at *
    generalize (A⁻¹).1 1 1 = e at *
    trans (a * e - b * c) • (T.dd 0 1 (T.bi T.R 1 1) - T.dd 1 1 (T.bi T.R 0 1))
    · module
    · rw [d, one_smul]
  · simp only [U13curl.axialCurl, map_sub, lr.rot_dd, m.R_vector, inv_dg, Fin.sum_univ_two, inv_one,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one' (Fin 2)),
      Matrix.one_apply_ne (one_ne_zero' (Fin 2))]
    simp
    module
  · simp only [U13curl.axialCurl, map_sub, lr.rot_dd, m.R_vector, inv_up, Fin.sum_univ_two, inv_one,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one' (Fin 2)),
      Matrix.one_apply_ne (one_ne_zero' (Fin 2))]
    simp

/-- The algebra of [OA Curl identity §1 (4)], with `Map/CurlFromLine.lean` for the constants. -/
theorem curlExact (sp : LabelSpaces T) (ro : LabelRotations T) (ld : LabelCharges T) (m : Multiplet T)
    (lr : LabelRules T) {E₀ : T.L}
    (one : ∀ E ∈ T.dim 8, T.LeftScalar 2 E → Highest T E → ∃ c : ℂ, E = c • E₀)
    {χ : T.L} (hd : χ ∈ T.dim 7) (hs : T.LeftScalar 3 χ) (hh : Highest T χ)
    (live : T.δb 0 (T.δb 1 χ) ≠ 0) : CurlExact T := by
  obtain ⟨X, Xd, Xl, Xw, Xu⟩ := descend sp ro hd hs hh
  have left (α V) (h : ∀ A, T.rot (A, 1) V = V) (A) : T.rot (A, 1) (T.δb α V) = T.δb α V := by
    rw [lr.rot_δb, h, inv_one]
    fin_cases α <;> simp [Fin.sum_univ_two]
  have wχ (z : ℂˣ) : T.rot (1, Sl2.dg z) χ = (z : ℂ) ^ 3 • χ := hs.2 _ _ (by simp [Sl2.dg])
  have z0 (z : ℂˣ) : (z : ℂ) ≠ 0 := z.ne_zero
  let E := (3 : ℂ) • T.δb 0 χ + T.δb 1 X
  have hE : T.LeftScalar 2 E := by
    refine ⟨fun A => ?_, weight_iff fun z => ?_⟩
    · simp only [E, map_add, map_smul, left _ _ hs.1, left _ _ Xl]
    · simp only [E, map_add, map_smul, lr.rot_δb, wχ, Xw, inv_dg, Fin.sum_univ_two]
      have k : (z : ℂ)⁻¹ * (z : ℂ) ^ 3 = (z : ℂ) ^ 2 := by field_simp; ring
      simp [smul_smul, k]
      module
  have uE : Highest T E := fun t => by
    simp only [E, map_add, map_smul, lr.rot_δb, hh t, Xu, inv_up, Fin.sum_univ_two]
    simp
    module
  have e1 : T.δb 1 E = (-3 : ℂ) • T.δb 0 (T.δb 1 χ) := by
    have a := lr.anti 1 0 χ
    have b := lr.anti 1 1 X
    have b' : T.δb 1 (T.δb 1 X) = 0 := by
      have : (2 : ℂ) • T.δb 1 (T.δb 1 X) = 0 := by rw [two_smul, b]
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    simp only [E, map_add, map_smul, b', add_zero, eq_neg_of_add_eq_zero_left a]
    module
  obtain ⟨c, hc⟩ := one E (add_mem (Submodule.smul_mem _ _ (ld.δ_dim 0 7 χ hd).2) (ld.δ_dim 1 7 X Xd).2) hE uE
  obtain ⟨a1, a2, a3⟩ := axial_type sp lr m
  obtain ⟨c', hc'⟩ := one _ a1 a2 a3
  have c0 : c ≠ 0 := fun h => by
    rw [hc, h, zero_smul, map_zero] at e1
    exact live ((smul_eq_zero.mp e1.symm).resolve_left (by norm_num))
  have ax : U13curl.axialCurl T = (c' / c) • E := by
    rw [hc', hc, smul_smul, div_mul_cancel₀ _ c0]
  have cu := U13curl.curl_eq m (lr.comm 1)
  rw [ax, map_smul, e1, smul_smul, smul_smul, ← map_smul] at cu
  refine ⟨_, Submodule.smul_mem _ _ (ld.δ_dim 1 7 χ hd).2, ⟨fun A => ?_, weight_iff fun z => ?_⟩, fun t D hD => ?_, cu⟩
  · rw [map_smul, left _ _ hs.1]
  · rw [map_smul, lr.rot_δb, wχ, inv_dg, smul_comm]
    congr 1
    simp [Fin.sum_univ_two, smul_smul]
    ring_nf
  · have : D = Sl2.up t := Subtype.ext hD
    rw [this, map_smul, lr.rot_δb, hh t, inv_up]
    simp [Fin.sum_univ_two]

end Curl

/-- **Glue for `Curl`.** -/
theorem curl_of_leaves (hF : P.FieldOperators) (hL : P.LorentzRestored) (hQ : P.Supercharges) (hM : P.CurrentMultiplet)
    (hA : P.AnomalyNonzero) (inj : ∀ s, EnergyZero (P.limit s).T → FieldInjective (P.limit s).T)
    (h1 : LabelAlgebra P) (h2 : SpinTable P) (h3 : SquareNotClosed P) : P.Curl := by
  intro s e
  obtain ⟨⟨E₀, one⟩, χ, hd, hs, hh, hn⟩ := h2 s e (inj s e)
  have lr := h1 s e
  have wχ (z : ℂˣ) : (P.limit s).T.rot (1, Sl2.dg z) χ = (z : ℂ) ^ 3 • χ := hs.2 _ _ (by simp [Sl2.dg])
  refine curlExact (hF s).1 (hL s e).1 (hQ s e).1 (hM s e) lr one hd hs hh
    (h3 s e (inj s e) lr (hM s e) (hA s e) _ (((hQ s e).1.δ_dim 1 7 χ hd).2) ⟨fun A => ?_, weight_iff fun z => ?_⟩ hn)
  · rw [lr.rot_δb, hs.1, inv_one]; simp [Fin.sum_univ_two]
  · rw [lr.rot_δb, wχ, inv_dg]
    simp [Fin.sum_univ_two, smul_smul]
    ring_nf

/-! ## Rotations -/

section Rotations
variable {T : Theory}

/-- `SL(2)` is generated by the two one-parameter groups. -/
theorem sl2_induction {p : SL2 → Prop} (hu : ∀ t, p (Sl2.up t)) (hl : ∀ t, p (Sl2.lo t))
    (hm : ∀ A B, p A → p B → p (A * B)) (A : SL2) : p A := by
  have gen : ∀ A : SL2, A.1 1 0 ≠ 0 → p A := by
    intro A c0
    have d := A.2
    rw [Matrix.det_fin_two] at d
    have : A = Sl2.up ((A.1 0 0 - 1) / A.1 1 0) * Sl2.lo (A.1 1 0) * Sl2.up ((A.1 1 1 - 1) / A.1 1 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Sl2.up, Sl2.lo, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
      linear_combination -d
    rw [this]
    exact hm _ _ (hm _ _ (hu _) (hl _)) (hu _)
  by_cases c0 : A.1 1 0 = 0
  · have d := A.2
    rw [Matrix.det_fin_two, c0, mul_zero, sub_zero] at d
    have : A = A * Sl2.lo 1 * Sl2.lo (-1) := by
      rw [mul_assoc]
      have : Sl2.lo 1 * Sl2.lo (-1) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Sl2.lo, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, mul_one]
    rw [this]
    refine hm _ _ (gen _ ?_) (hl _)
    simp [Sl2.lo, Matrix.mul_apply, Fin.sum_univ_two, c0]
    exact right_ne_zero_of_mul (d ▸ one_ne_zero)
  · exact gen A c0

/-- From infinitesimal to finite rotations. -/
theorem rotationTrivial (ro : LabelRotations T) (lr : LabelRules T)
    (h : ∀ u : ℂ → SL2, u = Sl2.up ∨ u = Sl2.lo → ∀ n, ∀ V ∈ T.dim (n + 1), T.δb 0 V = 0 →
      ∃ W ∈ T.dim n, ∀ ℓ : T.L →ₗ[ℂ] ℂ, HasDerivAt (fun t : ℂ => ℓ (T.rot (u t, 1) V)) (ℓ (T.δb 0 W)) 0) :
    RotationTrivial T := by
  intro n
  have cm (A V) : T.rot (A, 1) (T.δb 0 V) = T.δb 0 (T.rot (A, 1) V) := by
    rw [lr.rot_δb, inv_one]; simp [Fin.sum_univ_two]
  have closed (A : SL2) {V} (hV : V ∈ T.dim (n + 1)) (h0 : T.δb 0 V = 0) :
      T.rot (A, 1) V ∈ T.dim (n + 1) ∧ T.δb 0 (T.rot (A, 1) V) = 0 :=
    ⟨ro.rot_dim _ _ _ hV, by rw [← cm, h0, map_zero]⟩
  have mul (A B : SL2) (V) : T.rot (A * B, 1) V = T.rot (A, 1) (T.rot (B, 1) V) := by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  let I₀ : Submodule ℂ T.L := (T.dim n).map (T.δb 0)
  have line (u : ℂ → SL2) (hu : u = Sl2.up ∨ u = Sl2.lo) (u0 : u 0 = 1) (add : ∀ a b, u (a + b) = u a * u b) (t : ℂ)
      {V} (hV : V ∈ T.dim (n + 1)) (h0 : T.δb 0 V = 0) : T.rot (u t, 1) V - V ∈ I₀ := by
    by_contra hn
    obtain ⟨ℓ, l0, l1⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hn inferInstance
    refine l0 ?_
    have der (t : ℂ) : HasDerivAt (fun t : ℂ => ℓ (T.rot (u t, 1) V)) 0 t := by
      obtain ⟨c1, c2⟩ := closed (u t) hV h0
      obtain ⟨W, hW, hd⟩ := h u hu n _ c1 c2
      have a := hd ℓ
      rw [show ℓ (T.δb 0 W) = 0 from
        (Submodule.mem_bot ℂ).mp (l1 ▸ Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hW))] at a
      rw [show (0 : ℂ) = t - t by ring] at a
      have b := a.comp_sub_const t t
      refine b.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_) |>.congr_deriv (by ring)
      simp only
      rw [← mul, ← add, sub_add_cancel]
    have := is_const_of_deriv_eq_zero (fun t => (der t).differentiableAt) (fun t => (der t).deriv) t 0
    simp only at this
    rw [map_sub, this, u0, show ((1, 1) : SL2 × SL2) = 1 from rfl, map_one, Module.End.one_apply, sub_self]
  have all (A : SL2) : ∀ V ∈ T.dim (n + 1), T.δb 0 V = 0 → T.rot (A, 1) V - V ∈ I₀ := by
    refine sl2_induction (p := fun A => ∀ V ∈ T.dim (n + 1), T.δb 0 V = 0 → T.rot (A, 1) V - V ∈ I₀)
      (fun t V hV h0 => line _ (Or.inl rfl) Sl2.up_zero (fun a b => ?_) t hV h0)
      (fun t V hV h0 => line _ (Or.inr rfl) Sl2.lo_zero (fun a b => ?_) t hV h0) (fun A B hA hB V hV h0 => ?_) A
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Sl2.up, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Sl2.lo, Matrix.mul_apply, Fin.sum_univ_two]
    · obtain ⟨c1, c2⟩ := closed B hV h0
      have := add_mem (hA _ c1 c2) (hB V hV h0)
      rwa [sub_add_sub_cancel, ← mul] at this
  intro V hV h0 A
  obtain ⟨W, hW, e⟩ := all A V hV h0
  exact ⟨W, hW, e.symm⟩

end Rotations

/-- **Glue for `RotationsOnCohomology`.** -/
theorem rotations_of_leaves (hL : P.LorentzRestored) (hC : P.Curl) (inj : ∀ s, EnergyZero (P.limit s).T → FieldInjective (P.limit s).T)
    (h1 : LabelAlgebra P)
    (h2 : InfinitesimalExact P) : P.RotationsOnCohomology :=
  fun s e => rotationTrivial (hL s e).1 (h1 s e) (h2 s e (inj s e) (hC s e))

/-! ## Expansion -/

section Expansion
variable {T : Theory} {n m : ℕ}

theorem shape_mono {κ r r' : ℝ} (h : r ≤ r') : Shape κ r ⊆ Shape κ r' := fun _ p => ⟨p.1, p.2.1.trans h, p.2.2⟩

/-- Coefficients, energy norm and point products give the expansion of `SYM`. -/
theorem shortDistance (K : Kernel T n m) (hK : K.Energy) (h1 : ∀ V, ∃ b, IsPoint T V b)
    (h2 : ∀ V W x y, x ≠ y → x 0 = 0 → y 0 = 0 → ∃ B, IsPair T V W x y B) : Nonempty (T.ShortDistance n m) := by
  obtain ⟨weight, δ, r, δ0, r0, hr⟩ := hK
  have le κ : Shape κ (min (K.r₀ κ) (r κ)) ⊆ Shape κ (K.r₀ κ) := shape_mono (min_le_left _ _)
  refine ⟨{ order := K.order, weight := weight, δ := δ, δ_pos := δ0, c := K.c, D := K.D, D_mem := K.D_mem
            r₀ := fun κ => min (K.r₀ κ) (r κ), r₀_pos := fun κ => lt_min (K.r₀_pos κ) (r0 κ)
            covariant := K.covariant, remainder := ?_, growth := ?_, continuous := ?_ }⟩
  · intro κ V hV W hW
    obtain ⟨C, hC⟩ := hr κ V hV W hW
    refine ⟨C, fun x y p x0 y0 f g e hf hg he v w s hs => ?_⟩
    obtain ⟨b, hb⟩ := h1 (K.D x y V W)
    obtain ⟨B, hB⟩ := h2 V W x y p.1 x0 y0
    have lim := (((hB f g hf hg v w).sub_const (K.c x y V W * ⟪(w : T.H), (v : T.H)⟫_ℂ)).sub (hb e he v w)).norm
    have bd := hC x y (shape_mono (min_le_right _ _) p) x0 y0 B b hB hb v w
    refine (lim.eventually_le_const (lt_add_of_le_of_pos bd hs)).mono fun j hj => ?_
    simpa only [Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right] using hj
  · intro κ V hV W hW ℓ
    obtain ⟨C, N, h⟩ := K.growth κ V hV W hW ℓ
    exact ⟨C, N, fun x y p => h x y (le κ p)⟩
  · intro κ V hV W hW ℓ
    exact ⟨(K.continuous κ V hV W hW ℓ).1.mono (le κ), (K.continuous κ V hV W hW ℓ).2.mono (le κ)⟩

end Expansion

/-- **Glue for `Expansion`.** -/
theorem expansion_of_leaves (h1 : EuclideanExpansion P) (h3 : PointProducts P) :
    P.Expansion := by
  intro s e n m
  obtain ⟨ω, _, h⟩ := h1 s e
  obtain ⟨K, _, _, hK⟩ := h n m (n + m) ⟨n + m, rfl⟩ (by omega)
  exact shortDistance K hK (h3 s e).1 (h3 s e).2

/-! ## Ring -/

section Ring
variable {T : Theory}

/-- The number of the pair at time zero is the value at two points one above the other. -/
theorem number_eq (S : T.ShortDistance 6 6) (hd : T.φ ∈ T.dim 6) (hφ : ∀ g, T.rot g T.φ = T.φ) (t : ℝ) :
    S.c (pair t) (-pair t) T.φ T.φ =
      S.c (EuclideanSpace.single 0 (-(t / 2))) (EuclideanSpace.single 0 (t / 2)) T.φ T.φ := by
  let A : SL2 := ⟨!![0, -I; -I, 0], by simp [Matrix.det_fin_two]⟩
  have hA : A.1 ∈ unitary M2 := by
    rw [unitary.mem_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  have h := (S.covariant A 1 hA (one_mem _) (pair t) (-pair t) (EuclideanSpace.single 0 (-(t / 2)))
    (EuclideanSpace.single 0 (t / 2)) ?_ ?_ T.φ hd T.φ hd).1
  · rw [hφ] at h; exact h.symm
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, pair, euc, tm, pauli, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [I_sq] <;> ring

/-- Linear algebra: if the closed vectors of a space `R` of finite dimension are images of vectors of `M`, then
each vector of `R` is an image plus a linear function of its variation. -/
theorem split_closed {L : Type*} [AddCommGroup L] [Module ℂ L] (q : L →ₗ[ℂ] L) (R M : Submodule ℂ L)
    (h : ∀ V ∈ R, q V = 0 → ∃ Y ∈ M, V = q Y) :
    ∃ y e : L →ₗ[ℂ] L, (∀ V, y V ∈ M) ∧ ∀ V ∈ R, V = q (y V) + e (q V) := by
  let f : R →ₗ[ℂ] L := q ∘ₗ R.subtype
  obtain ⟨C, hC⟩ := (LinearMap.ker f).exists_isCompl
  let p : R →ₗ[ℂ] LinearMap.ker f := (LinearMap.ker f).linearProjOfIsCompl C hC
  -- a linear primitive on closed vectors
  let g : M →ₗ[ℂ] L := q ∘ₗ M.subtype
  obtain ⟨g', hg'⟩ := g.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict g)
  have mem (v : LinearMap.ker f) : ((v : R) : L) ∈ LinearMap.range g := by
    obtain ⟨Y, hY, e⟩ := h _ (v : R).2 v.2
    exact ⟨⟨Y, hY⟩, e.symm⟩
  let y₀ : R →ₗ[ℂ] M := g' ∘ₗ (LinearMap.codRestrict (LinearMap.range g)
    (R.subtype ∘ₗ (LinearMap.ker f).subtype) mem) ∘ₗ p
  have hy₀ (v : R) : q (y₀ v) = ((p v : R) : L) := by
    have := congrArg (fun k => ((k (⟨_, mem (p v)⟩ : LinearMap.range g)) : L)) hg'
    exact this
  -- the rest depends on the variation only
  let d : R →ₗ[ℂ] L := R.subtype - R.subtype ∘ₗ (LinearMap.ker f).subtype ∘ₗ p
  have hd : LinearMap.ker f ≤ LinearMap.ker d := fun v hv => by
    have : p v = ⟨v, hv⟩ := Submodule.linearProjOfIsCompl_apply_left hC ⟨v, hv⟩
    simp [d, this]
  obtain ⟨e, he⟩ := LinearMap.exists_extend (p := LinearMap.range f)
    (((LinearMap.ker f).liftQ d hd) ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  obtain ⟨y, hy⟩ := LinearMap.exists_extend (p := R) y₀
  refine ⟨M.subtype ∘ₗ y, e, fun V => (y V).2, fun V hV => ?_⟩
  have a : y V = y₀ ⟨V, hV⟩ := congrArg (fun k => k ⟨V, hV⟩) hy
  have b : e (q V) = d ⟨V, hV⟩ := by
    have := congrArg (fun k => k (⟨f ⟨V, hV⟩, ⟨_, rfl⟩⟩ : LinearMap.range f)) he
    refine Eq.trans this ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    exact Submodule.liftQ_apply _ _ _
  change V = q (y V : L) + _
  rw [a, b, hy₀]
  simp [d]

/-- Left scalars of right weight one half, of dimension at most `11/2`. -/
def primitives (T : Theory) : Submodule ℂ T.L where
  carrier := {V | V ∈ T.dim 11 ∧ T.LeftScalar 1 V}
  add_mem' := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨add_mem a a', fun A => by rw [map_add, b, b'],
    fun z D h => by rw [map_add, c z D h, c' z D h, smul_add]⟩
  zero_mem' := ⟨zero_mem _, fun A => map_zero _, fun z D _ => by rw [map_zero, smul_zero]⟩
  smul_mem' := fun k _ ⟨a, b, c⟩ => ⟨Submodule.smul_mem _ k a, fun A => by rw [map_smul, b],
    fun z D h => by rw [map_smul, c z D h, smul_comm]⟩

theorem ringAt (S : T.ShortDistance 6 6) {ξ : ℂ} (hd : T.φ ∈ T.dim 6) (hφ : ∀ g, T.rot g T.φ = T.φ)
    (hc : ∀ x y : E4, x 0 < y 0 → S.c x y T.φ T.φ = ξ) {ch : Module.End ℂ T.L}
    (ex : ∀ V ∈ neutral T ch, T.δb 0 V = 0 → ∃ Y ∈ T.dim 11, T.LeftScalar 1 Y ∧ V = T.δb 0 Y)
    {A : ℝ → T.L} {K : ℕ} (hA : ∀ t, A t ∈ neutral T ch)
    (hD : ∀ t, 0 < t → S.D (pair t) (-pair t) T.φ T.φ - A t ∈ T.nonscalar)
    (gr : ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ t, 0 < t → t ≤ 1 → ‖ℓ (A t)‖ ≤ C / t ^ K) {δ r : ℝ} (δ0 : 0 < δ) (r0 : 0 < r)
    (sm : ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ t, 0 < t → t ≤ r → ‖ℓ (T.δb 0 (A t))‖ ≤ C * t ^ δ) : LatticeGap.RingAt T S ξ := by
  obtain ⟨y, e, hy, sp⟩ := split_closed (T.δb 0) (neutral T ch) (primitives T) fun V hV h0 => by
    obtain ⟨Y, a, b, c⟩ := ex V hV h0
    exact ⟨Y, ⟨a, b⟩, c⟩
  have dec (t) : T.δb 0 (y (A t)) + e (T.δb 0 (A t)) = A t := (sp _ (hA t)).symm
  refine ⟨fun t => y (A t), fun t => e (T.δb 0 (A t)), δ, K, δ0, fun t => hy _, fun t ht => ?_, fun t _ g => ?_,
    ⟨0, fun t ht _ => ?_⟩, fun ℓ => ?_⟩
  · rw [sub_sub, dec]; exact hD t ht
  · rw [dec]; exact (hA t).2.1 g
  · rw [number_eq S hd hφ, hc _ _ (by simp; linarith), sub_self, norm_zero, zero_mul]
  · obtain ⟨C₁, h₁⟩ := gr (ℓ ∘ₗ y)
    obtain ⟨C₂, h₂⟩ := sm (ℓ ∘ₗ e)
    obtain ⟨C₃, h₃⟩ := gr (ℓ ∘ₗ e ∘ₗ T.δb 0)
    refine ⟨max C₁ (max C₂ (|C₃| / r ^ K / r ^ δ)), fun t t0 t1 => ⟨?_, ?_⟩⟩
    · have p : 0 < t ^ δ := Real.rpow_pos_of_pos t0 _
      have pr : 0 < r ^ δ := Real.rpow_pos_of_pos r0 _
      by_cases h : t ≤ r
      · exact (h₂ t t0 h).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) p.le)
      · have h' : r ≤ t := (not_le.mp h).le
        refine (h₃ t t0 t1).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) p.le))
        have a : C₃ / t ^ K ≤ |C₃| / r ^ K := div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity)
          (pow_le_pow_left₀ r0.le h' K)
        have b : r ^ δ ≤ t ^ δ := Real.rpow_le_rpow r0.le h' δ0.le
        refine a.trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ pr]
        exact mul_le_mul_of_nonneg_left b (by positivity)
    · exact (h₁ t t0 t1).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

end Ring

/-- **Glue for `Ring`.** -/
theorem ring_of_leaves (fo : P.FieldOperators) (lr : P.LorentzRestored) (su : P.Supercharges) (la : LabelAlgebra P) (hM : P.CurrentMultiplet) (hC : P.Curl)
    (hI : ∀ s, EnergyZero (P.limit s).T → FieldInjective (P.limit s).T) (h1 : PairConstant P)
    (h2 : NeutralExact P) (h3 : NeutralExpansion P) (h4 : AverageClosed) : P.Ring := by
  intro s e
  obtain ⟨ξ, G, hG, hξ⟩ := h1 s e
  obtain ⟨ch, hch, ex⟩ := h2 s e (hI s e) (hC s e)
  obtain ⟨S, num, A, K, hA, hD, gr⟩ := h3 s e ch hch
  obtain ⟨δ, r, δ0, r0, sm⟩ := h4 _ (fo s).1 (lr s e).1 (su s e).1 (la s e) (fo s).2 (lr s e).2 (su s e).2 (hM s e) (hI s e) S A (fun t => (hA t).2.1) hD
  exact ⟨S, ξ, ringAt S (hM s e).φ_dim.1 (fun g => ((hM s e).φ_scalar g).1)
    (fun x y h => (num G hG x y h).trans (hξ x y h)) ex hA hD gr δ0 r0 sm⟩

end LatticeDag.Ring

#print axioms LatticeDag.Ring.labelRules
#print axioms LatticeDag.Ring.curl_of_leaves
#print axioms LatticeDag.Ring.rotations_of_leaves
#print axioms LatticeDag.Ring.expansion_of_leaves
#print axioms LatticeDag.Ring.ring_of_leaves
