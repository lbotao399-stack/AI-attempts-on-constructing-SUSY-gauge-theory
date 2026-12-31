import LatticeGap.Xi.Ensemble

/-!
# The nodes that serve `Programme.XiNonzero`

`ξ` is the constant value of `⟨φ(x) φ(y)⟩` in the limit theory. The notes prove `ξ ≠ 0` on a second,
small torus P of fixed side `d` (`Ensemble.lean`). There a positive lower bound is possible, because
the volume stays fixed while the cutoff is removed. The bound is then carried to A.

* `PairSaturation` (U15): on the lattice P the renormalized pair is at least `c > 0`.
* `PeriodicFunctional` (U16): the correlation functions of P have limits `ν`. They are local, they
  see the labels of A and they have the same short-distance expansion as A.
* `AuxiliaryTransfer` (U17): a statement without lattice. Then `ν(φφ)` is the same constant as in A.

Three further statements are used by the note and have no number upstream:
`EuclideanSymmetry`, `PlusField` and `TwoPointIsXi`.

`OA` is `n1/research/overlap_adjoint_20261205`, `MG` is `n1/research/mass_gap_20261227`.
All sources have gluino mass zero.

**Two masses.** A has the gluino mass `m` of the trajectory, which may be a residual mass that tends to
zero. P is always exactly massless: the zero modes that make its pair positive exist only at mass zero.
Where a number of A is used inside P, it is the number of A at mass zero. This holds for the
renormalization too: a composite field can need a counterterm `m a⁻³ M` with an operator `M` of lower
dimension. Such a term cancels in A at mass `m` and diverges in P. So P uses a second renormalization
`Auxiliary.R0`, the one of A at mass zero. That the limits of A at mass `m` are those at mass zero is
part of `PeriodicFunctional`. If the trajectory is massless, `R0` is the renormalization of A and there
is nothing to compare.

One trajectory serves this part and the vacuum energy. [OA Gap application §1 (1), (2)] fixes, in this
order: the profiles and support reserves, `L` and the letter weight, the reference `x` (large), `n₀`
and `d`, the cutoffs, the coupling `x + δ` outside one null set, the periods, then subsequences.
All but the last subsequences belong to the choice of the `Programme`.
-/

noncomputable section

open scoped BigOperators Topology SchwartzMap InnerProductSpace
open MeasureTheory Filter Complex Matrix GoT GoT.Theory

namespace LatticeGap.Xi

/-! ## Euclidean functionals of a continuum theory -/

/-- Labels with test functions. -/
abbrev Word (L : Type) := List (L × Test)

def tests {L : Type} (l : Word L) : List Test := l.map Prod.snd

/-- `∂_μ f` in the coordinates of `E4`. -/
def partialT (μ : Fin 4) (f : Test) : Test :=
  LineDeriv.lineDerivOpCLM ℂ Test (EuclideanSpace.single μ (1 : ℝ)) f

/-- Compact, disjoint supports in `ℝ⁴`. -/
def SepA (l : List Test) : Prop :=
  (∀ f ∈ l, HasCompactSupport f) ∧ l.Pairwise fun f g : Test => Disjoint (tsupport f) (tsupport g)

/-- `|x_μ| < d`: two periods in each direction. -/
def cube (d : ℝ) : Set E4 := {x | ∀ μ, |x μ| < d}

/-- The two points are different on the torus of side `d`. -/
def Apart (d : ℝ) (x y : E4) : Prop := ∀ k : Fin 4 → ℤ, ∃ μ, x μ ≠ y μ + d * k μ

/-- Compact supports in the cube which are disjoint on the torus. -/
def SepP (d : ℝ) (l : List Test) : Prop :=
  (∀ f ∈ l, HasCompactSupport f ∧ tsupport f ⊆ cube d) ∧
    l.Pairwise fun f g : Test => ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Apart d x y

/-- What a limit of local lattice correlation functions satisfies on any torus. `dom` lists the
allowed supports. -/
structure Rules (T : Theory) (dom : List Test → Prop) (ν : Word T.L → ℂ) : Prop where
  one : ν [] = 1
  label : ∀ (l₁ l₂ : Word T.L) (V W : T.L) (c : ℂ) (f : Test), dom (tests (l₁ ++ (V, f) :: l₂)) →
    ν (l₁ ++ (c • V + W, f) :: l₂) = c * ν (l₁ ++ (V, f) :: l₂) + ν (l₁ ++ (W, f) :: l₂)
  test : ∀ (l₁ l₂ : Word T.L) (V : T.L) (c : ℂ) (f g : Test), dom (tests (l₁ ++ (V, f) :: l₂)) →
    dom (tests (l₁ ++ (V, g) :: l₂)) →
    ν (l₁ ++ (V, c • f + g) :: l₂) = c * ν (l₁ ++ (V, f) :: l₂) + ν (l₁ ++ (V, g) :: l₂)
  even : ∀ (l₁ l₂ : Word T.L) (V W : T.L) (f g : Test), dom (tests (l₁ ++ (V, f) :: (W, g) :: l₂)) →
    T.par V = V → ν (l₁ ++ (V, f) :: (W, g) :: l₂) = ν (l₁ ++ (W, g) :: (V, f) :: l₂)
  odd : ∀ (l₁ l₂ : Word T.L) (V W : T.L) (f g : Test), dom (tests (l₁ ++ (V, f) :: (W, g) :: l₂)) →
    T.par V = -V → T.par W = -W →
    ν (l₁ ++ (V, f) :: (W, g) :: l₂) = -ν (l₁ ++ (W, g) :: (V, f) :: l₂)
  der : ∀ (l₁ l₂ : Word T.L) (V : T.L) (μ : Fin 4) (f : Test), dom (tests (l₁ ++ (V, f) :: l₂)) →
    ν (l₁ ++ (T.der μ V, f) :: l₂) = -ν (l₁ ++ (V, partialT μ f) :: l₂)
  translate : ∀ (v : E4) (l l' : Word T.L),
    List.Forall₂ (fun p q => q.1 = p.1 ∧ ∀ x, q.2 (x + v) = p.2 x) l l' →
    dom (tests l) → dom (tests l') → ν l' = ν l
  bound : ∀ (k : ℕ) (V : Fin k → T.L) (K : Fin k → Set E4), (∀ j, IsCompact (K j)) →
    (∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) → dom (List.ofFn f)) →
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ f : Fin k → Test, (∀ j, tsupport (f j) ⊆ K j) →
      ‖ν (List.ofFn fun j => (V j, f j))‖ ≤ C * ∏ j, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)

/-- One test function may be moved by a period. -/
def Periodic (T : Theory) (d : ℝ) (ν : Word T.L → ℂ) : Prop :=
  ∀ (l₁ l₂ : Word T.L) (V : T.L) (f f' : Test) (k : Fin 4 → ℤ) (v : E4), (∀ μ, v μ = d * k μ) →
    (∀ x, f' (x + v) = f x) → SepP d (tests (l₁ ++ (V, f) :: l₂)) →
    SepP d (tests (l₁ ++ (V, f') :: l₂)) → ν (l₁ ++ (V, f') :: l₂) = ν (l₁ ++ (V, f) :: l₂)

/-- The sum over the factors of `l` of the word with this factor varied by `δ`. An odd `δ` passes the
earlier factors with their parity signs. -/
def varied {T : Theory} (δ : Module.End ℂ T.L) (ω : Word T.L → ℂ) : Word T.L → Word T.L → ℂ
  | _, [] => 0
  | pre, (V, g) :: l => ω (pre ++ (δ V, g) :: l) + varied δ ω (pre ++ [(T.par V, g)]) l

/-- The odd current `J` is conserved, its flux around one field is the variation `δ` of this field,
and the total variation of a word has expectation value zero.
[OA Schedule symmetry, Lemma 1 (a), Theorem 1, Theorem 2; MG Nonvanishing (2) for `ω`] -/
structure Flux (T : Theory) (ω : Word T.L → ℂ) (J : Fin 4 → T.L) (δ : Module.End ℂ T.L) : Prop where
  odd : ∀ μ, T.par (J μ) = -J μ
  conserved : ∑ μ, T.der μ (J μ) = 0
  ward : ∀ (V : T.L) (g F : Test) (l : Word T.L), SepA (tests ((V, g) :: l)) → HasCompactSupport F →
    (∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1) →
    (∀ f ∈ tests l, Disjoint (tsupport F) (tsupport f)) →
    ∑ μ, ω ((J μ, partialT μ F) :: (V, g) :: l) = ω ((δ V, g) :: l)
  total : ∀ l, SepA (tests l) → varied δ ω [] l = 0

/-- The chiral charge modulo four, `ch = i^charge`. The plus gluino has charge one, `φ` has charge
two, `q = Q̄_-` raises the charge by one. The last clause is the algebraic input of the note: a
neutral scalar of dimension at most six that is closed under `q` is a `q`-variation.
[OA Chiral ring relation §1 and Theorem 1 (b); OA Schedule charge equivariance §4] -/
structure ChargeFour (T : Theory) (ω : Word T.L → ℂ) (ch : Module.End ℂ T.L) : Prop where
  order : ch ^ 4 = 1
  invariant : ∀ l, SepA (tests l) → ω (l.map fun p => (ch p.1, p.2)) = ω l
  dim : ∀ n, ∀ V ∈ T.dim n, ch V ∈ T.dim n
  rot : ∀ g V, ch (T.rot g V) = T.rot g (ch V)
  φ : ch T.φ = -T.φ
  δb : ∀ α V, ch (T.δb α V) = I • T.δb α (ch V)
  exact : ∀ V ∈ T.dim 12, (∀ g, T.rot g V = V) → ch V = V → T.δb 0 V = 0 →
    ∃ Y ∈ T.dim 11, V = T.δb 0 Y

/-- The Euclidean correlation functions of the A limit on separated words, with zero vacuum energy.
[OA Schedule symmetry, Lemma 1, Theorems 1 and 2] -/
structure EuclideanVacuum (T : Theory) (ω : Word T.L → ℂ) (ch : Module.End ℂ T.L) : Prop where
  rules : Rules T SepA ω
  flux : ∀ α, Flux T ω (fun μ => T.J μ α) (T.δ α)
  fluxb : ∀ α, Flux T ω (fun μ => T.Jb μ α) (T.δb α)
  rotate : ∀ (A B : SL2), A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ l l' : Word T.L,
    List.Forall₂ (fun p q => q.1 = T.rot (A, B) p.1 ∧
      ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → q.2 x' = p.2 x) l l' →
    SepA (tests l) → ω l' = ω l
  four : ChargeFour T ω ch
  /-- The fields are centered. -/
  centered : ∀ (V : T.L) (f : Test), HasCompactSupport f → ω [(V, f)] = 0
  /-- A label that vanishes in all words is zero. -/
  separating : ∀ V, V ≠ 0 → ∃ (g : Test) (l : Word T.L), SepA (tests ((V, g) :: l)) ∧
    ω ((V, g) :: l) ≠ 0

/-- `h(y) = r⁻⁴ χ((y - z)/r)`. -/
def Scaled (r : ℝ) (z : E4) (χ h : Test) : Prop := ∀ y, h y = ((r ^ 4)⁻¹ : ℂ) * χ (r⁻¹ • (y - z))

/-- The product of two fields at distance of order `r_j` is a number plus one field, up to a power
of `r_j`. The field `D j` **and the number** are the same in `ω` and `ν`. The number is the A
expectation of the pair. `r` is the sequence of spacings of the interior levels. Dimensions `n, m, q`
are in halves, and `q` is a dimension of the parity of the product.
[MG Periodic functional (9)] -/
def CommonExpansion (T : Theory) (d : ℝ) (ω ν : Word T.L → ℂ) (r : ℕ → ℝ) : Prop :=
  ∀ (n m q : ℕ), Even (n + m + q) → ∀ V ∈ T.dim n, ∀ W ∈ T.dim m,
    (T.par V = V ∨ T.par V = -V) → (T.par W = W ∨ T.par W = -W) →
    ∀ χ₁ χ₂ ψ : Test, SepA [χ₁, χ₂] → HasCompactSupport ψ → (∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y) →
      ∫ x, ψ x = 1 →
    ∃ D : ℕ → T.L, (∀ j, D j ∈ T.dim q) ∧
      ∀ h₁ h₂ e : ℕ → E4 → Test, (∀ j z, Scaled (r j) z χ₁ (h₁ j z)) →
        (∀ j z, Scaled (r j) z χ₂ (h₂ j z)) → (∀ j z, Scaled (r j) z ψ (e j z)) →
        ∀ (l : Word T.L) (K : Set E4), IsCompact K →
          (SepA (tests l) → (∀ f ∈ tests l, Disjoint K (tsupport f)) →
            ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
              ‖ω ((V, h₁ j z) :: (W, h₂ j z) :: l) - ω [(V, h₁ j z), (W, h₂ j z)] * ω l -
                ω ((D j, e j z) :: l)‖ ≤ C * r j ^ (((q : ℝ) + 2 - n - m) / 2 - 1 / 10)) ∧
          (SepP d (tests l) → K ⊆ cube d →
            (∀ f ∈ tests l, ∀ x ∈ K, ∀ y ∈ tsupport f, Apart d x y) →
            ∃ C : ℝ, ∀ᶠ j in atTop, ∀ z ∈ K,
              ‖ν ((V, h₁ j z) :: (W, h₂ j z) :: l) - ω [(V, h₁ j z), (W, h₂ j z)] * ν l -
                ν ((D j, e j z) :: l)‖ ≤ C * r j ^ (((q : ℝ) + 2 - n - m) / 2 - 1 / 10))

/-- `ω` belongs to the operators of `T`. -/
def EuclideanOf (T : Theory) (ω : Word T.L → ℂ) : Prop :=
  ∀ (k : ℕ) (V : Fin (k + 1) → T.L), ∃ W, Continues T V W ∧ ∀ f : Fin (k + 1) → Test,
    TimeOrdered f → ω (List.ofFn fun j => (V j, f j)) = ∫ x : Fin (k + 1) → E4,
      W (euclid x) * ∏ j, f j (x j)

/-! ## Closed statements -/

/-- **U17.** If a functional `ν` on a torus obeys the local rules, sees only the labels of `T` and has
the short-distance expansion of the vacuum functional `ω`, then the pair `φφ` has the same constant
in both. That `ν` obeys Ward identities is not assumed: the note derives them from the common
expansion. No sign or lower bound occurs here. [MG Nonvanishing §§1-3] -/
def AuxiliaryTransfer : Prop :=
  ∀ T : Theory, LabelClauses T → Operators T →
    ∀ (ω ν : Word T.L → ℂ) (ch : Module.End ℂ T.L) (d : ℝ) (r : ℕ → ℝ), 0 < d → (∀ j, 0 < r j) →
      Tendsto r atTop (𝓝 0) → EuclideanVacuum T ω ch → Rules T (SepP d) ν → Periodic T d ν →
      CommonExpansion T d ω ν r →
      ∀ ξ : ℂ, (∀ f g : Test, TimeOrdered ![f, g] →
          ω [(T.φ, f), (T.φ, g)] = ξ * (∫ x, f x) * ∫ x, g x) →
        ∀ f g : Test, SepP d [f, g] → ν [(T.φ, f), (T.φ, g)] = ξ * (∫ x, f x) * ∫ x, g x

/-- **No number upstream.** The number in the ring relation is the constant two-point function.
[OA Chiral ring relation, Theorem 2] -/
def TwoPointIsXi : Prop :=
  ∀ T : Theory, LabelClauses T → Operators T → ∀ ω : Word T.L → ℂ, EuclideanOf T ω →
    (∀ (V : T.L) (f : Test), HasCompactSupport f → ω [(V, f)] = 0) →
    ∀ (S : T.ShortDistance 6 6) (ξ : ℂ), RingAt T S ξ → ∀ f g : Test, TimeOrdered ![f, g] →
      ω [(T.φ, f), (T.φ, g)] = ξ * (∫ x, f x) * ∫ x, g x

/-! ## The lattice P beside a programme -/

/-- The bare plus bilinear `½ λᵀ C P₊ λ` in the integration variable `λ`. The notes write it in the
centered letter `X`, from which the contact `½ ηᵀ C⁻¹ η` is removed [OA Occupied words (1), (2)]. The
difference is a number: `P₊ D₀⁻¹ P₊ = P₊` for every gauge field at mass zero (`plus_contact`), which is
`3 a⁻³` per site. It diverges, so `plusA` and `Auxiliary.plus` subtract the mean value in A.
[MG Twisted pair §1; OA Running witness (1)] -/
def plusRaw : Raw :=
  (1 / 2 : ℂ) • ∑ α, ∑ β, ∑ a : Fin 3,
    (XuGap.ActualFiniteSU2OverlapU01.chargeSpin *
      ((1 / 2 : ℂ) • (1 + XuGap.ActualFiniteSU2OverlapU01.gradingSpin))) α β •
      (FreeAlgebra.ι ℂ (Letter.gluino [] α, a) * FreeAlgebra.ι ℂ (Letter.gluino [] β, a))

/-- Everything that is chosen for P, once for the programme. The spacing and the bare coupling are
those of A, the gluino mass is zero. The side does not depend on the period of A. -/
structure Auxiliary (P : Programme) where
  /-- The fixed physical side. -/
  d : ℝ
  d_pos : 0 < d
  lattice : ℕ → XuGap.ActualFiniteSU2OverlapU01.Geometry
  lattice_side : ∀ N, ((lattice N).n : ℝ) * P.tr.a N = d
  /-- The scalar that multiplies the bare bilinear. It is a number of A. `PlusField` fixes it.
  [MG Twisted pair (2)] -/
  Z : ℕ → ℕ → ℝ
  Z_pos : ∀ i N, 0 < Z i N
  /-- The renormalization of the fields of A at gluino mass zero. P uses it. -/
  R0 : Renormalization P.tr
  R0_massless : P.tr.Massless → R0 = P.R
  /-- The two profiles. -/
  f : Test
  g : Test
  f_nonneg : ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0
  g_nonneg : ∀ x, 0 ≤ (g x).re ∧ (g x).im = 0
  f_int : ∫ x, f x ≠ 0
  g_int : ∫ x, g x ≠ 0
  sep : SepP d [f, g]

/-- The correlation function of a list of renormalized fields of A. -/
def corrA {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) (l : Word Label) : ℂ :=
  LatticeGap.expect (tr.β i N) (tr.m i N) fun U => (l.map fun p => R.field i N p.1 p.2 U).prod

/-- The smeared bare plus bilinear on A, with the scalar `Z`, before the mean value is subtracted. -/
def plusSmear {P : Programme} (X : Auxiliary P) (i N : ℕ) (f : Test)
    (U : XuGap.ActualFiniteSU2OverlapU01.Config (P.tr.size i N)) : Obs (P.tr.size i N) :=
  (X.Z i N : ℂ) • ∑ x, (P.tr.a N ^ 4 : ℂ) • f (P.tr.pos i N x) •
    LatticeGap.polyAt (P.tr.a N) U x plusRaw

/-- The smeared plus bilinear on A minus its mean value. -/
def plusA {P : Programme} (X : Auxiliary P) (i N : ℕ) (f : Test)
    (U : XuGap.ActualFiniteSU2OverlapU01.Config (P.tr.size i N)) : Obs (P.tr.size i N) :=
  plusSmear X i N f U -
    algebraMap ℂ _ (LatticeGap.expect (P.tr.β i N) (P.tr.m i N) (plusSmear X i N f))

namespace Auxiliary

variable {P : Programme} (X : Auxiliary P)

abbrev size (N : ℕ) : ℕ := (X.lattice N).n

/-- The physical position of a site of the cover. The cover is the cube `(-d, d)⁴`. The grid is the
grid of A. -/
def pos (N : ℕ) (y : XuGap.ActualFiniteSU2OverlapU01.Site (2 * X.size N)) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    P.tr.a N * ((XuGap.ActualFiniteSU2OverlapU01.coord y (μ - 1)).val - (X.size N : ℝ))

/-- The renormalized field on P. The renormalization is that of A at mass zero on the lattice
`(i, N)`, and the number that is subtracted is the mean value **in A** at mass zero. [MG Periodic functional §1] -/
def field (i N : ℕ) (V : Label) (f : Test)
    (U : XuGap.ActualFiniteSU2OverlapU01.Config (X.size N)) : Obs (X.size N) :=
  (∑ y, (P.tr.a N ^ 4 : ℂ) • (X.R0.ren i N V).sum fun γ Q =>
      profile γ f (X.pos N y) • Magnetic.polyAt (P.tr.a N) U y Q) -
    algebraMap ℂ _ (LatticeGap.expect (P.tr.β i N) 0 (X.R0.smear i N V f))

def corr (i N : ℕ) (l : Word Label) : ℂ :=
  Magnetic.expect (P.tr.β i N) 0 fun U => (l.map fun p => X.field i N p.1 p.2 U).prod

/-- The smeared plus bilinear on P, with the scalar `Z` of A, minus the mean value in A at mass zero.
This mean value is the contact. It is not the mean value in P. -/
def plus (i N : ℕ) (f : Test) (U : XuGap.ActualFiniteSU2OverlapU01.Config (X.size N)) :
    Obs (X.size N) :=
  (X.Z i N : ℂ) • ∑ y, (P.tr.a N ^ 4 : ℂ) • f (X.pos N y) •
    Magnetic.polyAt (P.tr.a N) U y plusRaw -
    algebraMap ℂ _ (LatticeGap.expect (P.tr.β i N) 0 (plusSmear X i N f))

/-- The normalized pair of plus bilinears in P. -/
def pair (i N : ℕ) (f g : Test) : ℂ :=
  Magnetic.expect (P.tr.β i N) 0 fun U => X.plus i N f U * X.plus i N g U

end Auxiliary

/-- First the cutoff is removed at a fixed period of A, then this period goes to infinity. -/
def IterLim (F : ℕ → ℕ → ℂ) (c : ℂ) : Prop :=
  ∃ box : ℕ → ℂ, (∀ᶠ i in atTop, Tendsto (F i) atTop (𝓝 (box i))) ∧ Tendsto box atTop (𝓝 c)

/-- The words of A converge to `ω` along `q, e`, and `ω` depends only on the labels of the limit. -/
def IsLimitA {P : Programme} (s : Selection P.R) (q e : ℕ → ℕ)
    (ω : Word (P.limit s).T.L → ℂ) : Prop :=
  ∀ l : Word Label, SepA (tests l) →
    IterLim (fun i N => corrA P.R (s.p (q i)) (s.c (e N)) l)
      (ω (l.map fun p => ((P.limit s).read p.1, p.2)))

/-- The words of P converge to `ν`. Since `ν` is a function of the labels of the **A** limit, a field
that vanishes in A vanishes in P. [MG Periodic functional §1, assertion 2] -/
def IsLimitP {P : Programme} (X : Auxiliary P) (s : Selection P.R) (q e : ℕ → ℕ)
    (ν : Word (P.limit s).T.L → ℂ) : Prop :=
  ∀ l : Word Label, SepP X.d (tests l) →
    IterLim (fun i N => X.corr (s.p (q i)) (s.c (e N)) l)
      (ν (l.map fun p => ((P.limit s).read p.1, p.2)))

/-- In A the plus bilinear times `Z`, minus its mean value, has the same limit as the renormalized field `V`. -/
def PlusInA {P : Programme} (X : Auxiliary P) (s : Selection P.R) (V : Label) : Prop :=
  ∀ (f : Test) (l : Word Label), SepA (f :: tests l) →
    IterLim (fun i N => LatticeGap.expect (P.tr.β (s.p i) (s.c N)) (P.tr.m (s.p i) (s.c N))
        (fun U => plusA X (s.p i) (s.c N) f U *
          (l.map fun p => P.R.field (s.p i) (s.c N) p.1 p.2 U).prod) -
      corrA P.R (s.p i) (s.c N) ((V, f) :: l)) 0

/-- The same for the pair in P. -/
def PlusInP {P : Programme} (X : Auxiliary P) (s : Selection P.R) (q e : ℕ → ℕ) (V : Label) : Prop :=
  ∀ f g : Test, SepP X.d [f, g] →
    IterLim (fun i N => X.pair (s.p (q i)) (s.c (e N)) f g -
      X.corr (s.p (q i)) (s.c (e N)) [(V, f), (V, g)]) 0

/-! ## Statements about the construction -/

variable {P : Programme}

/-- **U14, microscopic analogue. Not used below.** There is a configuration of P such that near it the
overlap operator has exactly four zero modes, all of plus chirality, and its other singular values
are at least `c/n`. The plaquettes stay where the gauge weight is positive. The note proves this for the operator blocked to the terminal scale, which is
not defined in these files. [MG Twisted band (1), (5)] -/
def FourModes : Prop :=
  ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ (n : ℕ) [NeZero n], n₀ ≤ n → 4 ∣ n →
    ∃ U₀ : XuGap.ActualFiniteSU2OverlapU01.Config n, ∀ U : XuGap.ActualFiniteSU2OverlapU01.Config n,
      (∀ l i j, ‖XuGap.ActualFiniteSU2OverlapU01.fundamental (U l) i j -
        XuGap.ActualFiniteSU2OverlapU01.fundamental (U₀ l) i j‖ ≤ ((n : ℝ) ^ 4)⁻¹) →
      Magnetic.gaugeDensity 0 U ≠ 0 ∧
      Module.finrank ℂ ↥(LinearMap.ker (Magnetic.overlap U).mulVecLin) = 4 ∧
      (∀ v, Magnetic.overlap U *ᵥ v = 0 → XuGap.ActualFiniteSU2OverlapU01.chir *ᵥ v = v) ∧
      ∀ w, (∀ v, Magnetic.overlap U *ᵥ v = 0 → star v ⬝ᵥ w = 0) →
        (c / n) ^ 2 * ∑ i, ‖w i‖ ^ 2 ≤ ∑ i, ‖(Magnetic.overlap U *ᵥ w) i‖ ^ 2

/-- **U15.** The vacuum integral of P is positive, and the normalized pair of bilinears lies between two
positive constants, for all large periods of A and all large cutoffs.
[MG Twisted pair (4), divided by the vacuum line] -/
def PairSaturation (X : Auxiliary P) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    (0 < (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ∧
      (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).im = 0) ∧
    c ≤ (X.pair i N X.f X.g).re ∧ (X.pair i N X.f X.g).re ≤ C ∧ (X.pair i N X.f X.g).im = 0

/-- **U16.** Along a further subsequence the words of A and of P converge. The limit of P obeys the local
rules on its torus, is a function of the labels of A and has the expansion of A. A label that is
the plus bilinear in A is this bilinear in P. If A has a residual mass, this includes that its limits
are those at mass zero with the renormalization `X.R0` (upstream #1628).
[MG Periodic functional §1, (7), (8), (9); OA Gap application §1, "Fixed-period extraction"] -/
def PeriodicFunctional (X : Auxiliary P) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T →
    ∃ (q e : ℕ → ℕ) (ω ν : Word (P.limit s).T.L → ℂ) (r : ℕ → ℝ), StrictMono q ∧ StrictMono e ∧
      IsLimitA s q e ω ∧ IsLimitP X s q e ν ∧ Rules (P.limit s).T (SepP X.d) ν ∧
      Periodic (P.limit s).T X.d ν ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
      CommonExpansion (P.limit s).T X.d ω ν r ∧ ∀ V, PlusInA X s V → PlusInP X s q e V

/-- **No number upstream.** The field `φ` of the multiplet is the plus gluino bilinear of the lattice, up
to a factor. This is what ties the scalar `Z` to A.
[OA Supercharge algebra (13)-(16); the note normalizes the factor to one] -/
def PlusField (X : Auxiliary P) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T →
    ∃ (z : ℂ) (V : Label), z ≠ 0 ∧ (P.limit s).read V = z • (P.limit s).T.φ ∧ PlusInA X s V

/-- **No number upstream.** The Euclidean symmetries of the A limit. They belong to U10-U13.
[OA Schedule symmetry, Lemma 1, Theorems 1 and 2; OA Chiral ring relation, Theorem 1 (b)] -/
def EuclideanSymmetry (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∃ ch : Module.End ℂ (P.limit s).T.L,
    ∀ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ), StrictMono q → StrictMono e →
      IsLimitA s q e ω → EuclideanVacuum (P.limit s).T ω ch

end LatticeGap.Xi
