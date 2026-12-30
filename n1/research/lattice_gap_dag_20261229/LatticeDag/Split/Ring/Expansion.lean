import LatticeDag.Root
import LatticeGap.Checks.Bilinear

/-!
# `EuclideanExpansion` from one estimate and one lemma of analysis

`OA` is `n1/research/overlap_adjoint_20261205`.

* `ExpansionBound` (core): the coefficient of the notes with its two remainders, one beside separated words and one in energy norm.
* `remainder_of_sharp` (proved): the bound of the notes for the coefficient gives the bound by some power, which is enough for `RegularKernel`.
* `RegularKernel` (routine, closed): from such a coefficient one obtains one that is continuous and covariant.
* `separated_of_rep` (proved): the limits of the lattice words are `Separated`.
-/

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring

namespace LatticeDag.RingSplit

/-- `l'` is the word `l`, rotated by `(A, B)`. -/
def Turned (T : Theory) (A B : SL2) (l l' : Word T.L) : Prop :=
  List.Forall₂ (fun p q => q.1 = T.rot (A, B) p.1 ∧ ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → q.2 x' = p.2 x) l l'

/-- `c` is the number `ω(A_r)` of the notes: the two-point function of the fields at the points `x`, `y`. -/
def IsNumber (T : Theory) (ω : Word T.L → ℂ) (V W : T.L) (x y : E4) (c : ℂ) : Prop :=
  ∀ f g : ℕ → Test, ShrinksTo x f → ShrinksTo y g → Tendsto (fun j => ω [(V, f j), (W, g j)]) atTop (𝓝 c)

/-- For the pair `A = φ_V(x) φ_W(y)` there is a field `φ_D(0)` of dimension at most `q/2`, linear in `V` and `W`, such that
`A - ω(A) - φ_D(0)` is of the order `|x - y|^δ`, beside separated words and between powers of `1 + H`. `D` may depend on the bound `κ` for the shape. Nothing is said about
continuity in `x, y` or about rotations of `D`. The words may be rotated with the same constants: the
constants of the notes depend on bounds for the word only. -/
def Remainder (T : Theory) (ω : Word T.L → ℂ) (n m q : ℕ) : Prop :=
  ∃ (δ : ℝ) (weight : ℕ), 0 < δ ∧ ∀ κ : ℝ, ∃ (r : ℝ) (D : E4 → E4 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L), 0 < r ∧
    ∀ V ∈ T.dim n, ∀ W ∈ T.dim m,
      (∀ x y, D x y V W ∈ T.dim q) ∧
      (∃ (C : ℝ) (N : ℕ), ∀ x y, (x, y) ∈ Shape κ r → ∀ c, IsNumber T ω V W x y c → ‖c‖ ≤ C / dist x y ^ N) ∧
      (∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ (C : ℝ) (N : ℕ), ∀ x y, (x, y) ∈ Shape κ r → ‖ℓ (D x y V W)‖ ≤ C / dist x y ^ N) ∧
      (∀ l : Word T.L, SepA (tests l) → (∀ f ∈ tests l, (0 : E4) ∉ tsupport f) →
        ∃ C ρ : ℝ, 0 < ρ ∧ ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ l', Turned T A B l l' →
          ∀ x y, (x, y) ∈ Shape κ ρ → ∀ f g e : ℕ → Test, ShrinksTo x f → ShrinksTo y g → ShrinksTo 0 e → ∀ s > 0, ∀ᶠ j in atTop,
            ‖ω ((V, f j) :: (W, g j) :: l') - ω [(V, f j), (W, g j)] * ω l' - ω ((D x y V W, e j) :: l')‖ ≤ C * dist x y ^ δ + s) ∧
      ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ r → x 0 = 0 → y 0 = 0 → ∀ B b c, IsPair T V W x y B → IsPoint T (D x y V W) b →
        IsNumber T ω V W x y c → ∀ v w : T.U.smooth,
          ‖B w v - c * ⟪(w : T.H), (v : T.H)⟫_ℂ - b w v‖ ≤
            C * dist x y ^ δ * ‖(T.U.energy weight w : T.H)‖ * ‖(T.U.energy weight v : T.H)‖

/-- `Remainder` with the bound of the note for the coefficient `D`: the part of `D` of dimension more than `N/2` is at most of the order `|x - y|^((N+1)/2 - σ̄ - ε')`, where
`σ̄ + ε' = (q+2)/2 - δ`. These parts are seen by the functionals that vanish on `dim N`, as in `Frame.Sizes.down`. The radius is at most 1. The rest is the text of `Remainder`.
`ε'` is only what `δ` leaves: it need not be small, so the bound is good when `q` is the smallest dimension that the premise of the leaf allows. When `N` and `q` have the same parity, the note
gives half a power more. -/
def SharpRemainder (T : Theory) (ω : Word T.L → ℂ) (n m q : ℕ) : Prop :=
  ∃ (δ : ℝ) (weight : ℕ), 0 < δ ∧ ∀ κ : ℝ, ∃ (r : ℝ) (D : E4 → E4 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L), 0 < r ∧ r ≤ 1 ∧
    ∀ V ∈ T.dim n, ∀ W ∈ T.dim m,
      (∀ x y, D x y V W ∈ T.dim q) ∧
      (∃ (C : ℝ) (N : ℕ), ∀ x y, (x, y) ∈ Shape κ r → ∀ c, IsNumber T ω V W x y c → ‖c‖ ≤ C / dist x y ^ N) ∧
      (∀ (N : ℕ) (ℓ : T.L →ₗ[ℂ] ℂ), (∀ U ∈ T.dim N, ℓ U = 0) → ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ r →
        ‖ℓ (D x y V W)‖ ≤ C * dist x y ^ (((N : ℝ) - 1 - q) / 2 + δ)) ∧
      (∀ l : Word T.L, SepA (tests l) → (∀ f ∈ tests l, (0 : E4) ∉ tsupport f) →
        ∃ C ρ : ℝ, 0 < ρ ∧ ∀ A B : SL2, A.1 ∈ unitary M2 → B.1 ∈ unitary M2 → ∀ l', Turned T A B l l' →
          ∀ x y, (x, y) ∈ Shape κ ρ → ∀ f g e : ℕ → Test, ShrinksTo x f → ShrinksTo y g → ShrinksTo 0 e → ∀ s > 0, ∀ᶠ j in atTop,
            ‖ω ((V, f j) :: (W, g j) :: l') - ω [(V, f j), (W, g j)] * ω l' - ω ((D x y V W, e j) :: l')‖ ≤ C * dist x y ^ δ + s) ∧
      ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ r → x 0 = 0 → y 0 = 0 → ∀ B b c, IsPair T V W x y B → IsPoint T (D x y V W) b →
        IsNumber T ω V W x y c → ∀ v w : T.U.smooth,
          ‖B w v - c * ⟪(w : T.H), (v : T.H)⟫_ℂ - b w v‖ ≤
            C * dist x y ^ δ * ‖(T.U.energy weight w : T.H)‖ * ‖(T.U.energy weight v : T.H)‖

/-- There is no field of dimension below 3, so with `N = 5` the bound holds for every functional, and it is a bound by some power of the distance. -/
theorem remainder_of_sharp {T : Theory} (five : T.dim 5 = ⊥) {ω : Word T.L → ℂ} {n m q : ℕ} (h : SharpRemainder T ω n m q) : Remainder T ω n m q := by
  obtain ⟨δ, k, δ0, h⟩ := h
  refine ⟨δ, k, δ0, fun κ => ?_⟩
  obtain ⟨r, D, r0, r1, h⟩ := h κ
  refine ⟨r, D, r0, fun V hV W hW => ?_⟩
  obtain ⟨mem, num, size, word, energy⟩ := h V hV W hW
  refine ⟨mem, num, fun ℓ => ?_, word, energy⟩
  obtain ⟨C, hC⟩ := size 5 ℓ fun U hU => by rw [five, Submodule.mem_bot] at hU; rw [hU, map_zero]
  obtain ⟨M, hM⟩ := exists_nat_ge (-((((5 : ℕ) : ℝ) - 1 - q) / 2 + δ))
  refine ⟨|C|, M, fun x y hxy => (hC x y hxy).trans ?_⟩
  have d0 : 0 < dist x y := dist_pos.2 hxy.1
  have d1 : dist x y ≤ 1 := hxy.2.1.trans r1
  calc C * dist x y ^ ((((5 : ℕ) : ℝ) - 1 - q) / 2 + δ) ≤ |C| * dist x y ^ (-(M : ℝ)) :=
        mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_ge d0 d1 (by linarith)) (by positivity) (abs_nonneg C)
    _ = |C| / dist x y ^ M := by rw [Real.rpow_neg d0.le, Real.rpow_natCast, div_eq_mul_inv]

/-- The limit theories have no field of dimension below 3, because there is no gauge invariant label with one letter. -/
theorem dim_five {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (B : Built S G o M) : M.T.dim 5 = ⊥ := by
  rw [B.dim, labelDim_five, Submodule.map_bot]

/-- **Leaf, core.** The product of two fields is a number plus one field, with a remainder that is a positive power of the
distance. The same `D` serves beside the words and in energy norm. The components of `D` have the size of the note.
Source, `ϖ = q/2`, `σ̄ = (n+m)/2`, `δ = ϖ + 1 - σ̄ - ε'`, `z = 0`:
[OA `overlap_schedule_expansion_dec27.md`, lines 67-77, Theorem 1, (2)] "Let `ϖ ≥ w₀ - 1` be in the parity of the cluster and `ε' > 0`. For `0 < r ≤ r₀` there are
`D_r ∈ 𝒱_ϖ`, linear in each `V_i` and independent of `z` and `W`, with
`|ω(A_r(z)W) - ω(A_r) ω(W) - ω(Ō(D_r;δ_z)W)| ≤ C r^{ϖ+1-σ̄-ε'}`, `|(D_r)_{w,β}| ≤ C r^{w+|β|-σ̄-ε'}`."
[OA `overlap_schedule_expansion_operators_dec27.md`, lines 70-73, Theorem 2, (5)] "There is a number `l₁`, which depends on `ϖ`, `k` and `Δ` only, with
`‖(1+H)^{-l} ℛ_r (1+H)^{-l}‖ ≤ C_l r^{ϖ+1-σ̄-ε'}` (`l ≥ l₁`)."
Physics input: the uniform estimates of the renormalization group. -/
def ExpansionBound (P : Programme) : Prop :=
  ∀ s : Selection P.R, Surjective (P.limit s).read → EnergyZero (P.limit s).T → ∀ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ),
    StrictMono q → StrictMono e → IsLimitA s q e ω →
    ∀ n m o, Even (n + m + o) → n + m < o + 2 → SharpRemainder (P.limit s).T ω n m o

/-- **Leaf, routine.** A coefficient with small remainder can be replaced by one that is continuous and
covariant. Proof on paper: the number is the two-point kernel `K 2`. Choose finitely many words `l_j` away from `0` that
separate the labels of dimension at most `o/2` at the point `0`, with dual labels `d_j`, and put
`D₁(x,y) = Σ_j (K(x,y,l_j) - K 2 (x,y) ω(l_j)) d_j` ([OA Expansion (26)]). It is linear and continuous, and the estimate for `l_j` shows `D₁ - D = O(|x-y|^δ)`. The
average of `(A,B)⁻¹ D₁((A,B)x, (A,B)y; (A,B)V, (A,B)W)` over `SU(2) × SU(2)` ([OA Energy norm (20)]) is covariant; the estimates for the rotated words `l_j`
show that it still differs from `D` by `O(|x-y|^δ)`. So both remainders pass to it; for the energy one uses the bound of a point field
between powers of `1 + H` (`NeutralExp.pointField`). -/
def RegularKernel : Prop :=
  ∀ (T : Theory) (K : Ker T.L) (ω : Word T.L → ℂ), NeutralExp.Base T → Clauses T K → Rep K ω →
    (∀ (V : T.L) (f : Test), HasCompactSupport f → ω [(V, f)] = 0) →
    ∀ n m o, Remainder T ω n m o → ∃ k : Kernel T n m, k.order = o ∧ k.Euclidean ω ∧ k.Energy

/-- The limits of the lattice words are the correlation functions of the reconstructed theory, in any order of the times. -/
theorem separated_of_rep {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (B : Built S G o M)
    (cl : Clauses M.T (kernelOf G M B.onto)) {ω : Word M.T.L → ℂ} (r : Rep (kernelOf G M B.onto) ω) : Separated M.T ω where
  of k V := by
    choose U hU using fun j => B.onto (V j)
    have c := B.continues (k + 1) U
    simp only [hU] at c
    refine ⟨_, c, fun f hf => ?_⟩
    have sp : Sp f := (sepA_ofFn f).1 (TimeOrdered.sepA hf)
    rw [r (k + 1) (fun j => (V j, f j)) sp]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ box f
    · refine congrArg (· * _) ?_
      rw [B.value (k + 1) U x fun i j l => hf.2 i j l _ (hx i trivial) _ (hx j trivial), ← kernel_read B (box_inj sp hx)]
      simp only [hU]
    · simp only [prod_out hx, mul_zero]
  rules := rules cl r
  rotate := rotate cl r

variable {P : Programme} {E : Euclid P}

/-- **`EuclideanExpansion` from the core leaf and the routine leaf.** -/
theorem euclideanExpansion (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E)
    (reg : RegularKernel) (core : ExpansionBound P) : EuclideanExpansion P := by
  intro s e0
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  obtain ⟨e, he, hω⟩ := ChargeWitness.exists_limitA words s B
  have r := rep_of_limit words s B strictMono_id he hω
  have base : NeutralExp.Base (P.limit s).T :=
    { B.spaces, B.rotations, B.fields with
      spectrum := B.relativity.spectrum
      field_injective := mixtureInjective_of_leaves l c chosen s }
  exact ⟨_, separated_of_rep B cl r, fun n m o ev lt =>
    reg _ _ _ base cl r (fun V f hf => centered_of_limit B.onto hω V f hf) n m o (remainder_of_sharp (dim_five B) (core s B.onto e0 _ _ _ strictMono_id he hω n m o ev lt))⟩

end LatticeDag.RingSplit
