import ChargeLimit.Signs
import Mathlib.Analysis.InnerProductSpace.Completion

/-! Hilbert space from scalar word pairings. Null vectors are
removed by the separated completion. No faithful inner product
on the finite formal sums is assumed. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical

abbrev Formal := Word →₀ ℂ
abbrev End := Module.End ℂ Formal
abbrev MatrixEntry := Word → Word → ℂ

def ket (w : Word) : Formal := Finsupp.single w 1

def gram (K : MatrixEntry) (u v : Formal) : ℂ :=
  u.sum fun i a => v.sum fun j b => star a * b * K i j

@[simp] lemma gram_ket (K : MatrixEntry) (u v : Word) : gram K (ket u) (ket v) = K u v := by
  simp [gram,ket]

structure Positive (K : MatrixEntry) : Prop where
  hermitian : ∀ u v, star (K u v) = K v u
  nonnegative : ∀ u, 0 ≤ (gram K u u).re

structure Space (K : MatrixEntry) where
  H : Type
  [group : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  embed : Formal →ₗ[ℂ] H
  pairing : ∀ u v, ⟪embed u,embed v⟫_ℂ = gram K u v
  dense : DenseRange embed

attribute [instance] Space.group Space.inner Space.complete

variable {K : MatrixEntry}

theorem Positive.space (h : Positive K) : Nonempty (Space K) := by
  letI : PreInnerProductSpace.Core ℂ Formal := {
    inner := gram K
    conj_inner_symm := by
      intro u v
      unfold gram
      rw [Finsupp.sum_comm]
      simp only [map_finsuppSum,starRingEnd_apply,star_mul,star_star,h.hermitian]
      congr! 6
      ring
    add_left := by
      intro u v w
      unfold gram
      rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add,add_mul]
    smul_left := by
      intro u v a
      unfold gram
      rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum,← mul_assoc]
    re_inner_nonneg := h.nonnegative
  }
  letI : SeminormedAddCommGroup Formal :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ Formal := InnerProductSpace.ofCore _
  let j : Formal →ₗ[ℂ] UniformSpace.Completion Formal := UniformSpace.Completion.toComplₗᵢ.toLinearMap
  have hp (u v : Formal) : ⟪j u,j v⟫_ℂ = gram K u v := by
    change ⟪(u : UniformSpace.Completion Formal),(v : UniformSpace.Completion Formal)⟫_ℂ = _
    rw [UniformSpace.Completion.inner_coe]
    rfl
  have hd : DenseRange j := UniformSpace.Completion.denseRange_coe
  exact ⟨{ H := UniformSpace.Completion Formal, embed := j, pairing := hp, dense := hd }⟩

def hilbert (h : Positive K) : Space K := h.space.some

end ChargeLimit.GNS
