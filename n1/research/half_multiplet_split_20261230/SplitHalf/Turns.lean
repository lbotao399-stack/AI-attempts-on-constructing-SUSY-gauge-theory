import SplitHalf.Stmt

/-! # The nodes `PlusTurn` and `AxialTurn`: finite identities between `4 × 4` matrices -/

noncomputable section

open Matrix GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Symmetry Recon.Quarter
open XuGap.ActualFiniteSU2OverlapU01 (chargeSpin gammaSpin gradingSpin)

namespace SplitHalf

theorem sum_five {L : Type*} [AddCommMonoid L] (F : Fin 4 → Fin 4 → Fin 3 → Fin 4 → Fin 4 → L) :
    ∑ α, ∑ β, ∑ a, ∑ γ, ∑ δ, F α β a γ δ = ∑ γ, ∑ δ, ∑ a, ∑ β, ∑ α, F α β a γ δ := by
  have l : ∑ α, ∑ β, ∑ a, ∑ γ, ∑ δ, F α β a γ δ = ∑ p : Fin 4 × Fin 4 × Fin 3 × Fin 4 × Fin 4, F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have r : ∑ γ, ∑ δ, ∑ a, ∑ β, ∑ α, F α β a γ δ = ∑ p : Fin 4 × Fin 4 × Fin 3 × Fin 4 × Fin 4, F p.2.2.2.2 p.2.2.2.1 p.2.2.1 p.1 p.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [l, r]
  exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.1, p.2.2.2.2, p.2.2.1, p.2.1, p.1), fun q => (q.2.2.2.2, q.2.2.2.1, q.2.2.1, q.1, q.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

theorem quarter_bil (ρ σ : Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ) : quarter ρ σ (bil M) = bil ((spinT ρ σ)ᵀ * M * spinT ρ σ) := by
  have g (α a) : quarter ρ σ (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)) = ∑ β, spinT ρ σ α β • FreeAlgebra.ι ℂ (Letter.gluino [] β, a) := by
    rw [quarter_ι]; simp [qFactor, sign]
  simp only [bil, map_sum, map_smul, map_mul, g, Finset.sum_mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [sum_five]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by congr 1; ring

theorem bil_smul (c : ℂ) (M) : bil (c • M) = c • bil M := by
  simp only [bil, Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul]

theorem plusRaw_bil : plusRaw = (1 / 2 : ℂ) • bil (chargeSpin * ((1 / 2 : ℂ) • (1 + gradingSpin))) := by
  simp only [plusRaw, bil, Finset.smul_sum]

/-- `C`, `1 + γ₅` and `γ₅` over the Gaussian integers; the last index is the sign. -/
def cTable : Fin 4 → Fin 4 → GaussianInt := ![![0,-1,0,0], ![1,0,0,0], ![0,0,0,1], ![0,0,-1,0]]
def pTable (i j : Fin 4) : GaussianInt := if i = j ∧ i.1 < 2 then 2 else 0
def sTable (i j : Fin 4) : GaussianInt := if i = j then (if i.1 < 2 then 1 else -1) else 0

theorem c_table (i j) : chargeSpin i j = GaussianInt.toComplex (cTable i j) := by
  fin_cases i <;> fin_cases j <;> simp [chargeSpin, XuGap.ActualFiniteSU2OverlapU01.spinJ, gradingSpin, cTable, Matrix.mul_apply, Fin.sum_univ_four]

theorem p_table (i j) : (1 + gradingSpin) i j = GaussianInt.toComplex (pTable i j) := by
  fin_cases i <;> fin_cases j <;> simp [gradingSpin, pTable, Matrix.one_apply] <;> norm_num <;> exact (map_ofNat GaussianInt.toComplex 2).symm

theorem s_table (i j) : gradingSpin i j = GaussianInt.toComplex (sTable i j) := by
  fin_cases i <;> fin_cases j <;> simp [gradingSpin, sTable]

/-- `√2 · spinT`. -/
def wTable (ρ σ i j : Fin 4) : GaussianInt := (if i = j then 1 else 0) - ∑ k, gTable σ i k * gTable ρ k j

theorem w_table (ρ σ i j) : (1 - gammaSpin σ * gammaSpin ρ) i j = GaussianInt.toComplex (wTable ρ σ i j) := by
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, gamma_table, wTable, map_sub, map_sum, map_mul, apply_ite GaussianInt.toComplex,
      map_one, map_zero]

theorem spin_conj (ρ σ : Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (spinT ρ σ)ᵀ * M * spinT ρ σ = (1 / 2 : ℂ) • ((1 - gammaSpin σ * gammaSpin ρ)ᵀ * M * (1 - gammaSpin σ * gammaSpin ρ)) := by
  rw [spinT, transpose_smul, smul_mul_assoc, smul_mul_smul_comm, sq2]

theorem plusTurn : PlusTurn := by
  have k : ∀ ρ σ, ρ ≠ σ → ∀ i j, ∑ b, (∑ a, wTable ρ σ a i * ∑ l, cTable a l * pTable l b) * wTable ρ σ b j = 2 * ∑ l, cTable i l * pTable l j :=
      by decide +kernel
  intro ρ σ hn
  have e : (1 - gammaSpin σ * gammaSpin ρ)ᵀ * (chargeSpin * (1 + gradingSpin)) * (1 - gammaSpin σ * gammaSpin ρ) =
      (2 : ℂ) • (chargeSpin * (1 + gradingSpin)) := by
    ext i j
    have := congrArg GaussianInt.toComplex (k ρ σ hn i j)
    simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, w_table, c_table, p_table, smul_eq_mul]
    simpa only [map_sum, map_mul, map_ofNat] using this
  rw [plusRaw_bil, map_smul, quarter_bil, spin_conj, mul_smul_comm, mul_smul_comm, smul_mul_assoc, e, smul_comm (1 / 2 : ℂ) (2 : ℂ), smul_smul,
      smul_smul]
  norm_num

theorem axialTurn : AxialTurn := by
  have k : ∀ ρ σ, ρ ≠ σ → ∀ ν i j, ∑ b, (∑ a, wTable ρ σ a i * ∑ m, (∑ l, cTable a l * gTable ν l m) * sTable m b) * wTable ρ σ b j =
      2 * ((if ν = σ then -1 else 1) * ∑ m, (∑ l, cTable i l * gTable (Equiv.swap ρ σ ν) l m) * sTable m j) := by decide +kernel
  intro ρ σ hn ν
  have e : (1 - gammaSpin σ * gammaSpin ρ)ᵀ * (chargeSpin * gammaSpin ν * gradingSpin) * (1 - gammaSpin σ * gammaSpin ρ) =
      (2 : ℂ) • (dirSign σ ν : ℂ) • (chargeSpin * gammaSpin (Equiv.swap ρ σ ν) * gradingSpin) := by
    ext i j
    have := congrArg GaussianInt.toComplex (k ρ σ hn ν i j)
    simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, w_table, c_table, s_table, gamma_table, smul_eq_mul]
    simp only [map_sum, map_mul, map_ofNat, apply_ite GaussianInt.toComplex, map_neg, map_one] at this
    rw [this, dirSign]; split_ifs <;> simp
  rw [axialRaw, axialRaw, add_sub_cancel_right, add_sub_cancel_right, quarter_bil, spin_conj, e, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num,
      one_smul, bil_smul]

end SplitHalf
#print axioms SplitHalf.plusTurn
#print axioms SplitHalf.axialTurn
