import Paper.Symmetry
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Fresh literal signed physical Clifford lift on the ACTUAL
Paper.gamma and Paper.gammaFive. The historical
actualStationaryHPin source is missing. This implementation
chooses a harmless Gaussian-rational global phase for axis
transpositions. It is a fresh source candidate, not a claim
of historical byte or phase equality. Exact diagnostics of
all 384 signed physical channels accompany this file.
No native compilation has been run. -/
namespace Step17Source.Occupied.Marked
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section

abbrev ActualFreshSpinMatrix432 := Matrix (Fin 4) (Fin 4) ℂ

/-- Reflect physical axis i. Γ γ_i conjugation flips γ_i
and fixes every other Euclidean Clifford generator. -/
def actualFreshAxisPin432(i:Fin 4):ActualFreshSpinMatrix432 :=
  Paper.gammaFive*Paper.gamma i

/-- Transpose distinct physical axes i,j with unitary
normal Γ(γ_i−γ_j)/sqrt(2). The phase (1+i)/sqrt(2)
allows the exact normalization (1+i)/2. -/
def actualFreshSwapPin432(i j:Fin 4):ActualFreshSpinMatrix432 :=
  if i=j then 1 else
    (((1+Complex.I)/2:ℂ) • (Paper.gammaFive*(Paper.gamma i-Paper.gamma j)))

theorem actualFreshAxisPinUnitary432(i:Fin 4):
    actualFreshAxisPin432 i∈unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext s t
  fin_cases i <;> fin_cases s <;> fin_cases t <;>
    norm_num [actualFreshAxisPin432,Paper.gamma,Paper.gammaFive,
      Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_four] <;> ring

theorem actualFreshSwapPinUnitary432(i j:Fin 4):
    actualFreshSwapPin432 i j∈unitaryGroup (Fin 4) ℂ := by
  by_cases h:i=j
  · simp [actualFreshSwapPin432,h]
  · rw [mem_unitaryGroup_iff]
    ext s t
    fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases t <;>
      norm_num [actualFreshSwapPin432,Paper.gamma,Paper.gammaFive,
        Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_four] at h ⊢ <;> ring

/-- Sort the actual permutation's image of 0,1,2,3 in
that order. Each correction swaps the current value at
the next fixed coordinate with that coordinate. The
inverse product is the actual permutation. -/
def actualFreshPermutationPin432(σ:Equiv.Perm (Fin 4)):
    ActualFreshSpinMatrix432 :=
  let j0:=σ 0
  let q1:=σ.trans (Equiv.swap j0 0)
  let j1:=q1 1
  let q2:=q1.trans (Equiv.swap j1 1)
  let j2:=q2 2
  let q3:=q2.trans (Equiv.swap j2 2)
  let j3:=q3 3
  actualFreshSwapPin432 j0 0 *
    actualFreshSwapPin432 j1 1 *
    actualFreshSwapPin432 j2 2 *
    actualFreshSwapPin432 j3 3

theorem actualFreshPermutationPinUnitary432(σ:Equiv.Perm (Fin 4)):
    actualFreshPermutationPin432 σ∈unitaryGroup (Fin 4) ℂ := by
  unfold actualFreshPermutationPin432
  dsimp only
  exact mul_mem
    (mul_mem (mul_mem (actualFreshSwapPinUnitary432 _ _)
      (actualFreshSwapPinUnitary432 _ _))
      (actualFreshSwapPinUnitary432 _ _))
    (actualFreshSwapPinUnitary432 _ _)

def actualFreshOptionalAxisPin432(i:Fin 4)(pos:Bool):ActualFreshSpinMatrix432 :=
  if pos then 1 else actualFreshAxisPin432 i

theorem actualFreshOptionalAxisPinUnitary432(i:Fin 4)(pos:Bool):
    actualFreshOptionalAxisPin432 i pos∈unitaryGroup (Fin 4) ℂ := by
  cases pos <;> simp [actualFreshOptionalAxisPin432,actualFreshAxisPinUnitary432]

/-- The actual signed spatial action is sign-before-permutation:
the Clifford conjugation sends γ_i to eps_i γ_(σ i).
Global phases cancel in every endpoint spin push. -/
def actualFreshSignedPin432
    (σ:Equiv.Perm (Fin 4))(pos:Fin 4→Bool):ActualFreshSpinMatrix432 :=
  actualFreshPermutationPin432 σ *
    actualFreshOptionalAxisPin432 0 (pos 0) *
    actualFreshOptionalAxisPin432 1 (pos 1) *
    actualFreshOptionalAxisPin432 2 (pos 2) *
    actualFreshOptionalAxisPin432 3 (pos 3)

theorem actualFreshSignedPinUnitary432
    (σ:Equiv.Perm (Fin 4))(pos:Fin 4→Bool):
    actualFreshSignedPin432 σ pos∈unitaryGroup (Fin 4) ℂ := by
  unfold actualFreshSignedPin432
  exact mul_mem
    (mul_mem (mul_mem (mul_mem (actualFreshPermutationPinUnitary432 σ)
      (actualFreshOptionalAxisPinUnitary432 _ _))
      (actualFreshOptionalAxisPinUnitary432 _ _))
      (actualFreshOptionalAxisPinUnitary432 _ _))
    (actualFreshOptionalAxisPinUnitary432 _ _)

theorem actualFreshSignedPinEntryBound432
    (σ:Equiv.Perm (Fin 4))(pos:Fin 4→Bool)(i j:Fin 4):
    ‖actualFreshSignedPin432 σ pos i j‖≤1 :=
  entry_norm_bound_of_unitary (actualFreshSignedPinUnitary432 σ pos) i j

end
end Step17Source.Occupied.Marked
