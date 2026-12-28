import XuGap.ActualU2QuaternionicRowDilation
namespace XuGap.ActualU2RowDilationScale
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicRowDilation
variable {r s:ℕ}
theorem small_positive_gram_scale (F:QRows r s):
    ∃ a:ℝ,0<a ∧ (1-(a:ℂ)^2 • (F*Fᴴ)).PosSemidef := by
  let G:QMat r:=F*Fᴴ
  have hG:G.PosSemidef:=Matrix.posSemidef_self_mul_conjTranspose F
  let e:=hG.isHermitian.eigenvalues
  let M:ℝ:=1+∑ i,e i
  have hsum:0≤∑ i,e i:=Finset.sum_nonneg (fun i _=>hG.eigenvalues_nonneg i)
  have hM:1≤M:=by dsimp [M]; linarith
  have hMp:0<M:=by linarith
  let a:ℝ:=M⁻¹
  refine ⟨a,inv_pos.mpr hMp,?_⟩
  have hd (i:PairIndex r):0≤1-a^2*e i := by
    have hei:0≤e i:=hG.eigenvalues_nonneg i
    have he:e i≤∑ j,e j:=Finset.single_le_sum (fun j _=>hG.eigenvalues_nonneg j) (Finset.mem_univ i)
    have h1:e i≤M:=by dsimp [M]; linarith
    have ha: a^2*e i≤a^2*M:=mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hb:a^2*M=a := by dsimp [a]; field_simp; ring
    have hc:a≤1 := by dsimp [a]; exact (inv_le_one₀ hMp).mpr hM
    linarith
  let U:QMat r:=hG.isHermitian.eigenvectorUnitary
  have hU:U*Uᴴ=1:=Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.2
  have hspec:G=U*Matrix.diagonal (fun i=>(e i:ℂ))*Uᴴ:=hG.isHermitian.spectral_theorem
  have hdC:Matrix.PosSemidef (Matrix.diagonal (fun i:PairIndex r=>((1-a^2*e i:ℝ):ℂ))) :=
    Matrix.PosSemidef.diagonal (fun i=>by change (0:ℂ)≤((1-a^2*e i:ℝ):ℂ); rw [Complex.nonneg_iff]; exact ⟨hd i,rfl⟩)
  have hh:=hdC.mul_mul_conjTranspose_same U
  have he:1-(a:ℂ)^2 • G=U*Matrix.diagonal (fun i=>((1-a^2*e i:ℝ):ℂ))*Uᴴ := by
    rw [hspec]
    have hd0:Matrix.diagonal (fun i:PairIndex r=>((1-a^2*e i:ℝ):ℂ))=
        (1:QMat r)-(a:ℂ)^2 • Matrix.diagonal (fun i=>(e i:ℂ)) := by
      ext i j
      by_cases h:i=j
      · subst j; simp [Matrix.one_apply]
      · simp [Matrix.one_apply,h]
    rw [hd0,mul_sub,sub_mul,mul_one,hU,mul_smul_comm,smul_mul_assoc]
  rw [he]
  exact hh
theorem complete_quaternionic_row_dilation (F:QRows r s) (h:qRect F=F):
    ∃ a:ℝ,∃ S:QMat r,0<a ∧ qTransform S=S ∧
      Matrix.fromCols ((a:ℂ) • F) S*(Matrix.fromCols ((a:ℂ) • F) S)ᴴ=1 := by
  obtain ⟨a,ha,hp⟩:=small_positive_gram_scale F
  obtain ⟨S,hS,horth⟩:=actual_row_dilation_of_positive F h a hp
  exact ⟨a,S,ha,hS,horth⟩
#print axioms small_positive_gram_scale
#print axioms complete_quaternionic_row_dilation
end
end XuGap.ActualU2RowDilationScale
