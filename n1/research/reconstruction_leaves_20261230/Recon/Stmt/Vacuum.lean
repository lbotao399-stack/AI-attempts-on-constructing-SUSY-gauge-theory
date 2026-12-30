import LatticeDag.Split.WardHalf
import LatticeDag.Witness.Root

/-!
# Nodes: an odd charge with zero vacuum energy has no vacuum value beside odd words

`J 0` is the time component of an odd current, `Jb 0` its adjoint up to the sign. If the localized charge of `Jb` around `J` has vacuum value zero (the vacuum energy is zero),
then the graded commutator of the localized charge of `J` with any product of fields has vacuum value zero, if it does not depend on the edge of the charge profile (`ChargeVacuum`).

Proof. Let `Q = J(f)` with a profile of radius `n`, made of the translates of one bump by the points of a cube in `ℤ³`. Then `‖QΩ‖² + ‖Q*Ω‖²` is the vacuum value of an anticommutator, a double sum
of a function of finite support and sum zero over the cube, so only the boundary counts: `O(n²)` (`LatticeSum`, `ChargeNorm`). Let `B` be the mean of `~ n³` translates of the word at
spacelike distance from each other. They anticommute, so `‖BΩ‖² + ‖B*Ω‖² = O(n⁻³)` (`WordNorm`). The vacuum value of `QB + BQ` is the same for each translate, and it is at most `O(n) O(n^{-3/2})`.

`ChargeVacuum`, `FluxOfPair` and `WardConserves` give the leaf `OuterDecayHalf` (`Compose/Vacuum.lean`). Only `WardConserves` mentions a lattice.
-/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi

namespace Recon.Vac

/-- The vacuum value of an operator. -/
def ev (T : Theory) (A : Module.End ℂ T.U.smooth) : ℂ := ⟪(T.Ω : T.H), (A T.Ω : T.H)⟫_ℂ

/-- The word with the parity on each label. -/
def flipW {T : Theory} (l : Word T.L) : Word T.L := l.map fun p => (T.par p.1, p.2)

/-- The word moved by `y`. -/
def move {T : Theory} (y : E4) (l : Word T.L) : Word T.L := l.map fun p => (p.1, Deriv.tr y p.2)

/-- Every label is even or odd, and `b` tells whether the number of odd labels is odd. -/
inductive Parity (T : Theory) : Bool → Word T.L → Prop
  | nil : Parity T false []
  | even {b V g l} : T.par V = V → Parity T b l → Parity T b ((V, g) :: l)
  | odd {b V g l} : T.par V = -V → Parity T b l → Parity T (!b) ((V, g) :: l)

/-- The parity of labels commutes with the adjoint. -/
def StarPar (T : Theory) : Prop := ∀ V, T.par (T.star V) = T.star (T.par V)

/-- `J` and `Jb` are the time components of an odd current and of its mirror, and the localized charge of `Jb` around `J` has vacuum value zero: one component of `EnergyZero`. -/
structure Charge (T : Theory) (J Jb : T.L) : Prop where
  odd : T.par J = -J
  oddb : T.par Jb = -Jb
  star : T.star J = -Jb
  zero : ∀ (g f : Test) (ρ τ r : ℝ), InDiamond ρ g → 2 * ρ + τ < r → ChargeProfile τ r f → ev T (T.field Jb f * T.field J g + T.field J g * T.field Jb f) = 0

/-! ## Without a theory -/

/-- The cube `[-n,n]³` in `ℤ³`. -/
def box (n : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- **Node.** A function of finite support and sum zero: the double sum over the cube has only terms at the boundary. -/
def LatticeSum : Prop := ∀ c : (Fin 3 → ℤ) → ℂ, (support c).Finite → ∑ᶠ m, c m = 0 → ∃ C : ℝ, ∀ n : ℕ, ‖∑ k ∈ box n, ∑ l ∈ box n, c (l - k)‖ ≤ C * (n + 1) ^ 2

/-- The point `(0, k)`. -/
def pt (k : Fin 3 → ℤ) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cons 0 fun i => (k i : ℝ))

/-- **Node.** One real bump whose translates over the cube add up to a charge profile. -/
def Partition : Prop := ∃ (g : Test) (b : ℕ), HasCompactSupport g ∧ (∀ x, conj (g x) = g x) ∧
  ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r + b ≤ n → ChargeProfile 1 r (∑ k ∈ box n, Deriv.tr (pt k) g)

/-- **Node.** A charge profile moved in space is a charge profile with a smaller radius. -/
def ProfileShift : Prop := ∀ (τ r d : ℝ) (y : E4) (f : Test), y 0 = 0 → 0 ≤ d → d ≤ r → spaceSq y ≤ d ^ 2 → ChargeProfile τ r f → ChargeProfile τ (r - d) (Deriv.tr y f)

/-! ## Norms on the vacuum -/

/-- **Node.** Charges of growing radius with norm `O(n)` on the vacuum. -/
def ChargeNorm : Prop := ∀ T : Theory, Fields T → Locality T → ∀ J Jb : T.L, Charge T J Jb →
  ∃ (C : ℝ) (b : ℕ) (f : ℕ → Test), ∀ n : ℕ, (∀ r : ℝ, 0 ≤ r → r + b ≤ n → ChargeProfile 1 r (f n)) ∧
    ‖(T.field J (f n) T.Ω : T.H)‖ ^ 2 + ‖(T.field Jb (f n) T.Ω : T.H)‖ ^ 2 ≤ C * (n + 1) ^ 2

/-- **Node.** `~ m³` translates of an odd word within the distance `m`, whose sum has a norm on the vacuum like the root of their number. `A y` is the adjoint of the word moved by `y`. -/
def WordNorm : Prop := ∀ T : Theory, Fields T → Locality T → StarPar T → ∀ l : Word T.L, (∀ p ∈ l, HasCompactSupport p.2) → Parity T true l →
  ∃ (C : ℝ) (A : E4 → Module.End ℂ T.U.smooth), (∀ y (v w : T.U.smooth), ⟪(w : T.H), (wop T (move y l) v : T.H)⟫_ℂ = ⟪(A y w : T.H), (v : T.H)⟫_ℂ) ∧
    ∀ m : ℕ, ∃ Y : Finset E4, (m : ℝ) ^ 3 ≤ C * Y.card ∧ Y.Nonempty ∧ (∀ y ∈ Y, y 0 = 0 ∧ spaceSq y ≤ (m : ℝ) ^ 2) ∧
      ‖∑ y ∈ Y, (wop T (move y l) T.Ω : T.H)‖ ^ 2 + ‖∑ y ∈ Y, (A y T.Ω : T.H)‖ ^ 2 ≤ C * Y.card

/-- **Node**, from `ChargeNorm`, `WordNorm`, `ProfileShift`. If the vacuum value of the anticommutator with an odd word does not depend on the edge of the profile, it is zero. -/
def ChargeVacuum : Prop := ∀ T : Theory, Fields T → Locality T → StarPar T → ∀ J Jb : T.L, Charge T J Jb →
  ∀ l : Word T.L, (∀ p ∈ l, HasCompactSupport p.2) → Parity T true l → ∀ (c : ℂ) (R : ℝ),
    (∀ (f : Test) (r : ℝ), R ≤ r → ChargeProfile 1 r f → ev T (T.field J f * wop T l + wop T l * T.field J f) = c) → c = 0

/-- **Node.** An odd word has vacuum value zero, by the rotation by `2π`. -/
def OddWord : Prop := ∀ T : Theory, Fields T → Relativity T → ∀ l : Word T.L, Parity T true l → vev T l = 0

/-! ## The flux around one field -/

/-- **Node.** The vacuum value of the graded commutator of the localized charge with one field is the Euclidean flux around this field: `Energy.FluxAtRealTime` for any odd conserved current and any
field. For an even field both sides are zero. -/
def FluxOfPair : Prop := ∀ S G o M, Axioms S G o → ∀ B : Built S G o M, ∀ J : Fin 4 → M.T.L, (∀ μ, M.T.par (J μ) = -J μ) → ∑ μ, M.T.der μ (J μ) = 0 →
  ∀ (V : M.T.L) (g f h : Test) (ρ τ r : ℝ), InDiamond ρ g → 2 * ρ + τ < r → ChargeProfile τ r f → Energy.Plateau h g →
    ev M.T (M.T.field (J 0) f * M.T.field V g - M.T.field (M.T.par V) g * M.T.field (J 0) f) = ∑ μ, omegaOf (kernelOf G M B.onto) [(J μ, partialT μ h), (V, g)]

/-- **Node.** A current whose flux is a variation is conserved in the limit theory. The proof is that of `Energy.oddCurrents_of_conserved`. -/
def WardConserves : Prop := ∀ (P : Programme) (R' : Renormalization P.tr) (E : Euclid P), Ordered.SeparatedWordsO P R' E → LatticeFacts P E → ∀ (s : Selection P.R),
  Built s.S (E.G s) (E.o s) (P.limit s) → ∀ (J : Fin 4 → Label) (δ : Module.End ℂ Label), Ordered.FluxIsVariation P R' J δ →
    ∑ μ, (P.limit s).T.der μ ((P.limit s).read (J μ)) = 0

end Recon.Vac
