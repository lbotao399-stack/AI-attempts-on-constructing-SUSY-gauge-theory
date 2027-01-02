import ExactContacts.Site
import ExactContacts.Clover

/-! # A gauge-invariant crossed bilinear and the lower-dimensional clover square -/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualU1AdjointAlgebraU01
namespace ExactContacts

def singlet (p q : Letter) : Raw :=
  ∑ i : Fin 3, FreeAlgebra.ι ℂ (p, i) * FreeAlgebra.ι ℂ (q, i)

theorem columns (u : SU2) (j k : Fin 3) :
    (∑ i, (adjColor u i j : ℂ) * (adjColor u i k : ℂ)) = if j = k then 1 else 0 := by
  have h := congrArg (fun M : Mat3 => M j k) (adjoint_unitaryL u)
  simpa [Matrix.mul_apply, Matrix.star_apply, adMatrix, Matrix.one_apply] using h

theorem singlet_turn (p q : Letter) (u : SU2) : turn u (singlet p q) = singlet p q := by
  simp only [singlet, turn, map_sum, map_mul, FreeAlgebra.lift_ι_apply, Finset.sum_mul,
    Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, columns]
  simp

theorem singlet_dim (p q : Letter) {k : ℕ} (h : p.weight + q.weight ≤ k) :
    singlet p q ∈ polyDim k := by
  refine ⟨Submodule.sum_mem _ (fun i _ => ?_), singlet_turn p q⟩
  refine Submodule.subset_span ⟨[(p,i),(q,i)], by simp, ?_, ?_⟩
  · simpa [wordWeight] using h
  · simp [word]

def crossedField (μ ν α β : Fin 4) : Raw :=
  singlet (.gluino [μ,ν] α) (.gluino [ν,μ] β)

def gaugeSquare (μ ν : Fin 4) : Raw :=
  singlet (.curv [] μ ν) (.curv [] μ ν)

theorem crossed_dim (μ ν α β : Fin 4) : crossedField μ ν α β ∈ polyDim 14 :=
  singlet_dim _ _ (by simp [Letter.weight])

theorem square_dim (μ ν : Fin 4) : gaugeSquare μ ν ∈ polyDim 8 :=
  singlet_dim _ _ (by simp [Letter.weight])

variable {n : ℕ} [NeZero n]

theorem pair_sum (hn : 4 ≤ n) (U : Config n) (x : Site n)
    {μ ν : Fin 4} (d : μ ≠ ν) (α β : Fin 4) :
    (∑ i, pairAt U x (.gluino [μ,ν] α, i) (.gluino [ν,μ] β, i)) =
      ((3/4 : ℂ) - (fourFaces U x μ ν : ℂ) / 16) * chargeSpin α β := by
  simp only [pairAt, crossed_contact hn U d, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Complex.ofReal_sum,
    local_loss hn U x α d, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem wick_pair {X : Type} (o : X → Bool) (B : X → X → ℂ) (p q : X) :
    wick o B (FreeAlgebra.ι ℂ p * FreeAlgebra.ι ℂ q) =
      FreeAlgebra.ι ℂ p * FreeAlgebra.ι ℂ q - B p q • (1 : FreeAlgebra ℂ X) := by
  have e : wick o B (FreeAlgebra.ι ℂ q) = FreeAlgebra.ι ℂ q := by
    simpa only [mul_one, wick_one, cut_one, sub_zero] using wick_cons o B q 1
  have f : cut o (B p) (FreeAlgebra.ι ℂ q) = B p q • (1 : FreeAlgebra ℂ X) := by
    simpa only [mul_one, cut_one, mul_zero, smul_zero, add_zero] using cut_cons o (B p) q 1
  rw [wick_cons, e, f]

theorem crossed_lattice (hn : 4 ≤ n) (U : Config n) (x : Site n)
    {μ ν : Fin 4} (d : μ ≠ ν) (α β : Fin 4) :
    wick fermion (pairAt U x) (crossedField μ ν α β) =
      crossedField μ ν α β -
        (((3/4 : ℂ) - (fourFaces U x μ ν : ℂ) / 16) * chargeSpin α β) • (1 : Raw) := by
  simp only [crossedField, singlet, map_sum, wick_pair, Finset.sum_sub_distrib,
    ← Finset.sum_smul, pair_sum hn U x d]

theorem square_lattice (U : Config n) (x : Site n) (μ ν : Fin 4) :
    FreeAlgebra.lift ℂ (factorAt U x) (gaugeSquare μ ν) =
      ((∑ i, curvatureCoord U x μ ν i ^ 2 : ℝ) : ℂ) • (1 : Obs n) := by
  simp only [gaugeSquare, singlet, map_sum, map_mul, FreeAlgebra.lift_ι_apply,
    factorAt, List.foldr_nil, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, smul_smul, ← Finset.sum_smul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, pow_two]

end ExactContacts
