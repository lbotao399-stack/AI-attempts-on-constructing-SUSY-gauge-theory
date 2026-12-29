import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
namespace XuGap.NativePairSameSpanBasisChange947
noncomputable section
open scoped Matrix BigOperators InnerProductSpace
variable {E H:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Exact coefficient expansion of a vector in the span of four
orthonormal columns. No pointwise or measurable frame dependence. -/
theorem finite_frame_expansion (e:Fin 4→E) (he:Orthonormal ℂ e)
    (z:E) (hz:z∈Submodule.span ℂ (Set.range e)):
    z=∑ i,⟪e i,z⟫_ℂ • e i:=by
  obtain ⟨c,hc⟩:∃ c:Fin 4→ℂ,∑ i,c i • e i=z:=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
  have hc' (i:Fin 4):⟪e i,z⟫_ℂ=c i:=by
    rw [←hc,he.inner_right_fintype]
  rw [←hc] at hc' ⊢
  simp_rw [hc']
  
/-- Change between two actual four-column orthonormal frames of the
SAME span. W is their overlap matrix, independent of any profile. -/
theorem finite_same_span_basis_change (e e':Fin 4→E)
    (he:Orthonormal ℂ e) (he':Orthonormal ℂ e')
    (hspan:Submodule.span ℂ (Set.range e)=Submodule.span ℂ (Set.range e')):
    ∃ W:Matrix (Fin 4) (Fin 4) ℂ,W*Wᴴ=1 ∧
      (∀ j,e' j=∑ i,W i j • e i):=by
  let W:Matrix (Fin 4) (Fin 4) ℂ:=fun i j=>⟪e i,e' j⟫_ℂ
  have hForward(j:Fin 4):e' j=∑ i,W i j • e i:=by
    apply finite_frame_expansion e he
    rw [hspan]
    exact Submodule.subset_span ⟨j,rfl⟩
  have hReverse(k:Fin 4):e k=∑ j,star (W k j) • e' j:=by
    have hmem:e k∈Submodule.span ℂ (Set.range e'):=by
      rw [←hspan]
      exact Submodule.subset_span ⟨k,rfl⟩
    calc
      _=∑ j,⟪e' j,e k⟫_ℂ • e' j:=finite_frame_expansion e' he' (e k) hmem
      _=_:=by
        apply Finset.sum_congr rfl
        intro j _
        rw [show star (W k j)=⟪e' j,e k⟫_ℂ from inner_conj_symm (e' j) (e k)]
  refine ⟨W,?_,hForward⟩
  ext i k
  rw [Matrix.mul_apply,Matrix.one_apply]
  calc
    _=⟪e i,∑ j,star (W k j) • e' j⟫_ℂ:=by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.conjTranspose_apply,inner_smul_right]
      change W i j*star (W k j)=star (W k j)*W i j
      ring
    _=⟪e i,e k⟫_ℂ:=by rw [←hReverse k]
    _=_:=orthonormal_iff_ite.mp he i k

def readGram (L:E→ₗ[ℂ]H) (e:Fin 4→E):Matrix (Fin 4) (Fin 4) ℂ:=
  fun i j=>⟪L (e i),L (e j)⟫_ℂ

/-- A single same-span change matrix conjugates every read Gram.
The site read can be the actual unscaled lattice site evaluation. -/
theorem readGram_conj (L:E→ₗ[ℂ]H) (e e':Fin 4→E)
    (W:Matrix (Fin 4) (Fin 4) ℂ)
    (hExp:∀ j,e' j=∑ i,W i j • e i):
    readGram L e'=Wᴴ*readGram L e*W:=by
  ext i j
  change ⟪L (e' i),L (e' j)⟫_ℂ=_
  rw [hExp i,hExp j,map_sum,map_sum]
  simp only [map_smul,sum_inner,inner_smul_left,inner_sum,inner_smul_right]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,readGram,starRingEnd_apply]
  ring

end
end XuGap.NativePairSameSpanBasisChange947
#print axioms XuGap.NativePairSameSpanBasisChange947.finite_frame_expansion
#print axioms XuGap.NativePairSameSpanBasisChange947.finite_same_span_basis_change
#print axioms XuGap.NativePairSameSpanBasisChange947.readGram_conj
