import Recon.Stmt.QuarterMap
import LatticeDag.Split.Fields.Assemble2
import LatticeDag.Split.Charges.Halves

/-!
# The rotations of labels are the lattice rotations

`LatticeRotations` would replace two leaves of the DAG package, `Split.RotationsOnLabels` and `NameList.CurrentSpinHalf`; both follow from it (`Recon.Compose.QuarterSpin`, `QuarterRoot`).
This is an exchange, not a proof: the new clause `quarter` contains what the notes need for both, and there are two new conditions, `QuarterCovariant` and `QuarterCurrent`,
that have to be proved for the maps and the current of the notes.

The lattice direction `ρ` is the axis `ρ + 1` of `E4`; the time axis `0` of `E4` is the lattice direction `3`.
-/

noncomputable section

open scoped ComplexConjugate
open Matrix GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.OneMap

namespace Recon.Quarter

/-- **The lift of the quarter turn** `h e_ρ = e_σ`, `h e_σ = -e_ρ`: with `t_μ = tm (μ + 1)` it is `A = (1 + t_σ t_ρ†)/√2`, `Bᵀ = (1 + t_ρ† t_σ)/√2`, so that
`euc (h x) = A (euc x) Bᵀ` (`lift_turn`). It is the end of the path `exp (θ t_σ t_ρ† / 2)`, `0 ≤ θ ≤ π/2`, as `spinT`; the other lift is `(-A, -B)`. -/
def IsLift (ρ σ : Fin 4) (κ : SL2 × SL2) : Prop :=
  κ.1.1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + tm (σ + 1) * (tm (ρ + 1))ᴴ) ∧ κ.2.1ᵀ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + (tm (ρ + 1))ᴴ * tm (σ + 1))

/-- **Condition on the renormalization, beside `OneMap.Covariant`; it has to be proved for the maps of the notes.** The renormalized fields on each lattice are covariant under the quarter turns.
The maps can be averaged over the finite group that the quarter turns generate with the reflections; the average keeps the size of the coefficients. This is not proved here: `OneMap.exists_mean` is for
commuting involutions. `X.R0`, `D.R` and the ordered map need the same average.
[OA overlap_schedule_reflection_dec26.md, §5, l.803-804: "All actual choices at each step have the symmetries of Fixed vacuum §3."; overlap_schedule_symmetry_dec26.md, §8 (a), l.557-558: "The map `r` commutes with these permutations by Older fields, Theorem 2 (c), `E_q` by the proof of Theorem 5 of Short, and `𝓛_{q,r}` by
Reflection §5"] -/
def QuarterCovariant {tr : Trajectory} (R : Renormalization tr) : Prop := ∀ ρ σ, ρ ≠ σ → ∀ V, fam R (lquarter ρ σ V) = fquarter ρ σ (fam R V)

/-- **Condition on the list of names, beside `ListConditions`; it has to be proved for the current of the notes.** The labels of `J` are a vector-spinor under the quarter turns, with the
normalization of the indices in `Theory.J`. A label that is a vector-spinor up to labels with field 0 can be averaged over the finite group.
[OA overlap_schedule_symmetry_dec26.md, §8 (a), l.555-559: "`J` and the maps `q_α, q̄_α̇` are covariant (Supercharge action §3, Remark 3) ... The same sources give the covariance of `J` and `J̄`"] -/
def QuarterCurrent (n : Names) : Prop := ∀ ρ σ, ρ ≠ σ → ∀ κ, IsLift ρ σ κ → ∀ γ b b',
  ∑ μ, tm μ b b' • lquarter ρ σ (n.J μ γ) = ∑ c, ∑ c', ∑ γ', ((κ.1⁻¹).1 b c * (κ.2⁻¹).1 b' c' * (κ.1⁻¹).1 γ γ') • ∑ μ, tm μ c c' • n.J μ γ'

/-- The two conditions on the data that come with `LatticeRotations`. -/
structure QuarterConditions {tr : Trajectory} (R : Renormalization tr) (n : Names) : Prop where
  maps : QuarterCovariant R
  current : QuarterCurrent n

/-- **The rotations of labels and the lattice**, for the `rot` of the notes. In place of `Split.RotationsOnLabels`.
`quarter`: on labels a lifted quarter turn acts as the lattice does, up to labels whose field is 0. The notes have no sentence for it; the proof by upstream (Issue 1686, comment 8226346601) uses
[OA overlap_schedule_symmetry_dec26.md, Theorem 1 (the generators `Σ` are unique), Theorem 3 (a) and its proof in §8]: `T(h) = D(h)⁻¹L(h)` commutes with all `D(u)`, so it is a representation of the
finite group; in the free coordinates it tends to 1 at short distance; so its characteristic polynomial is `(x-1)^d`, and it is 1. This needs `QuarterCovariant` for `P.R`: then the limit functional is
invariant under the quarter turns, and `L(h)` keeps the labels with field 0. It also needs that the free coordinates and `Θ` commute with the quarter turns [§8 (a), l.554-558].
Premises as for `RotationsOnLabels`: vacuum energy zero, because `D` exists only then [Theorem 2]; in the root `Energy.Choice P.tr` and `Energy.BoxFlux P n`. The proof does not use `full_turn` or
`CurrentSpinHalf`, and must not, since both are derived from this leaf.
It does not follow from `WordRotationO`: a discrete symmetry of the words could be put into `rot`.
`reflected`: the clause of `RotationsOnLabels`, unchanged. -/
structure LatticeRotations {P : Programme} (E : Euclid P) : Prop where
  quarter : ∀ s ρ σ, ρ ≠ σ → ∀ κ, IsLift ρ σ κ → ∀ V, lquarter ρ σ V - (E.o s).rot κ V ∈ null (E.G s)
  reflected : ∀ s (A A' : SL2), A.1 ∈ unitaryGroup (Fin 2) ℂ → A'.1 = A.1.map conj →
    ∀ V, (E.o s).star ((E.o s).rot (A, 1) V) - (E.o s).rot (1, A') ((E.o s).star V) ∈ null (E.G s)

/-! ## Checks of the lift -/

theorem sq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- `tm` over the Gaussian integers. -/
def tTable : Fin 4 → Fin 2 → Fin 2 → GaussianInt :=
  ![![![1, 0], ![0, 1]], ![![0, ⟨0, -1⟩], ![⟨0, -1⟩, 0]], ![![0, -1], ![1, 0]], ![![⟨0, -1⟩, 0], ![0, ⟨0, 1⟩]]]

theorem tm_table (μ i j) : tm μ i j = GaussianInt.toComplex (tTable μ i j) := by
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [tm, pauli, tTable, GaussianInt.toComplex_def]

theorem tmH_table (μ i j) : (tm μ)ᴴ i j = GaussianInt.toComplex (star (tTable μ j i)) := by
  rw [conjTranspose_apply, tm_table, GaussianInt.toComplex_star]; rfl

/-- An identity between the products in the lift is one over the Gaussian integers. -/
theorem lift_mul {ρ σ : Fin 4} (h : ρ ≠ σ) :
    tm σ * (tm ρ)ᴴ * (tm σ * (tm ρ)ᴴ) = -1 ∧ (tm ρ)ᴴ * tm σ * ((tm ρ)ᴴ * tm σ) = -1 := by
  have k : ∀ ρ σ, ρ ≠ σ → ∀ i j, (∑ k, (∑ l, tTable σ i l * star (tTable ρ k l)) * (∑ l, tTable σ k l * star (tTable ρ j l)) = if i = j then -1 else 0) ∧
      ∑ k, (∑ l, star (tTable ρ l i) * tTable σ l k) * (∑ l, star (tTable ρ l k) * tTable σ l j) = if i = j then -1 else 0 := by decide
  constructor <;> ext i j
  · have := congrArg GaussianInt.toComplex (k ρ σ h i j).1
    simp only [mul_apply, tm_table, tmH_table, Matrix.neg_apply, Matrix.one_apply]
    simp only [map_sum, map_mul] at this
    rw [this]; split_ifs <;> simp
  · have := congrArg GaussianInt.toComplex (k ρ σ h i j).2
    simp only [mul_apply, tm_table, tmH_table, Matrix.neg_apply, Matrix.one_apply]
    simp only [map_sum, map_mul] at this
    rw [this]; split_ifs <;> simp

theorem half_sq {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M * M = -1) :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + M)) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + M)) = M := by
  rw [smul_mul_smul_comm, sq2, add_mul, mul_add, mul_add, h]
  simp only [one_mul, mul_one]
  module

/-- Four quarter turns are `(-1, -1)`. -/
theorem lift_four {ρ σ : Fin 4} (h : ρ ≠ σ) {κ : SL2 × SL2} (l : IsLift ρ σ κ) : κ * (κ * (κ * κ)) = (-1, -1) := by
  have ⟨a, b⟩ := lift_mul (ρ := ρ + 1) (σ := σ + 1) (by simpa using h)
  have key {A : SL2} {M : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + M)) (hM : M * M = -1) : A * (A * (A * A)) = -1 := by
    refine Subtype.ext ?_
    change A.1 * (A.1 * (A.1 * A.1)) = ((-1 : SL2) : Matrix (Fin 2) (Fin 2) ℂ)
    have e : A.1 * A.1 = M := by rw [hA]; exact half_sq hM
    rw [← mul_assoc, e, hM]; simp
  have hB : (κ.2.transpose).1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + (tm (ρ + 1))ᴴ * tm (σ + 1)) := l.2
  refine Prod.ext (key l.1 a) ?_
  have := congrArg SpecialLinearGroup.transpose (key hB b)
  have e : κ.2 * (κ.2 * (κ.2 * κ.2)) = (κ.2.transpose * (κ.2.transpose * (κ.2.transpose * κ.2.transpose))).transpose := by
    refine Subtype.ext ?_
    change κ.2.1 * (κ.2.1 * (κ.2.1 * κ.2.1)) = (κ.2.1ᵀ * (κ.2.1ᵀ * (κ.2.1ᵀ * κ.2.1ᵀ)))ᵀ
    simp only [transpose_mul, transpose_transpose, mul_assoc]
  change κ.2 * (κ.2 * (κ.2 * κ.2)) = -1
  rw [e, this]
  refine Subtype.ext ?_
  change ((-1 : SL2) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = _
  simp

/-- There is a lift. -/
theorem exists_lift {ρ σ : Fin 4} (h : ρ ≠ σ) : ∃ κ, IsLift ρ σ κ := by
  have k : ∀ ρ σ, ρ ≠ σ → (∑ l, tTable σ 0 l * star (tTable ρ 0 l) + ∑ l, tTable σ 1 l * star (tTable ρ 1 l) = 0) ∧
      (∑ l, tTable σ 0 l * star (tTable ρ 0 l)) * (∑ l, tTable σ 1 l * star (tTable ρ 1 l)) - (∑ l, tTable σ 0 l * star (tTable ρ 1 l)) * (∑ l, tTable σ 1 l * star (tTable ρ 0 l)) = 1 ∧
      (∑ l, star (tTable ρ l 0) * tTable σ l 0 + ∑ l, star (tTable ρ l 1) * tTable σ l 1 = 0) ∧
      (∑ l, star (tTable ρ l 0) * tTable σ l 0) * (∑ l, star (tTable ρ l 1) * tTable σ l 1) - (∑ l, star (tTable ρ l 0) * tTable σ l 1) * (∑ l, star (tTable ρ l 1) * tTable σ l 0) = 1 := by
    decide
  obtain ⟨a, b, c, d⟩ := k (ρ + 1) (σ + 1) (by simpa using h)
  have det {M : Matrix (Fin 2) (Fin 2) ℂ} (t : M 0 0 + M 1 1 = 0) (d : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + M)).det = 1 := by
    rw [det_smul, det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply, Fintype.card_fin, pow_two, sq2]
    simp only [if_true, zero_ne_one, one_ne_zero, if_false, zero_add]
    linear_combination (1 / 2) * t + (1 / 2) * d
  have m (i j) : (tm (σ + 1) * (tm (ρ + 1))ᴴ) i j = GaussianInt.toComplex (∑ l, tTable (σ + 1) i l * star (tTable (ρ + 1) j l)) := by
    simp only [mul_apply, tm_table, tmH_table, map_sum, map_mul]
  have m' (i j) : ((tm (ρ + 1))ᴴ * tm (σ + 1)) i j = GaussianInt.toComplex (∑ l, star (tTable (ρ + 1) l i) * tTable (σ + 1) l j) := by
    simp only [mul_apply, tm_table, tmH_table, map_sum, map_mul]
  have d1 := det (M := tm (σ + 1) * (tm (ρ + 1))ᴴ) (by rw [m, m, ← map_add, a, map_zero]) (by simp only [m, ← map_mul, ← map_sub]; rw [b, map_one])
  have d2 := det (M := (tm (ρ + 1))ᴴ * tm (σ + 1)) (by rw [m', m', ← map_add, c, map_zero]) (by simp only [m', ← map_mul, ← map_sub]; rw [d, map_one])
  exact ⟨(⟨_, d1⟩, ⟨_, (det_transpose _).trans d2⟩), rfl, transpose_transpose _⟩

/-- The lift moves the axes as `h` does. -/
theorem lift_turn {ρ σ : Fin 4} (h : ρ ≠ σ) {κ : SL2 × SL2} (l : IsLift ρ σ κ) (ν : Fin 4) :
    κ.1.1 * tm (ν + 1) * κ.2.1ᵀ = (dirSign σ ν : ℂ) • tm (Equiv.swap ρ σ ν + 1) := by
  have k : ∀ ρ σ, ρ ≠ σ → ∀ ν i j, ∑ k, (∑ l, ((if i = l then 1 else 0) + ∑ m, tTable (σ + 1) i m * star (tTable (ρ + 1) l m)) * tTable (ν + 1) l k) *
      ((if k = j then 1 else 0) + ∑ m, star (tTable (ρ + 1) m k) * tTable (σ + 1) m j) = (if ν = σ then -2 else 2) * tTable (Equiv.swap ρ σ ν + 1) i j := by decide +kernel
  rw [l.1, l.2, smul_mul_assoc, smul_mul_smul_comm, sq2]
  ext i j
  have := congrArg GaussianInt.toComplex (k ρ σ h ν i j)
  simp only [Matrix.smul_apply, mul_apply, Matrix.add_apply, Matrix.one_apply, tm_table, tmH_table, smul_eq_mul]
  simp only [map_sum, map_mul, map_add, apply_ite GaussianInt.toComplex, map_one, map_zero, map_neg, map_ofNat] at this
  rw [this, dirSign]
  split_ifs <;> simp

end Recon.Quarter
