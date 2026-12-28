import XuGap.NativeGWPreferredGap947
import XuGap.NativeGWBlockGeometry947
namespace XuGap.NativeGWBlockBinding947
noncomputable section
open scoped InnerProductSpace
open XuGap.NativeGWActualProjection947 XuGap.NativeGWPreferredGap947 XuGap.NativeGWIndex947
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem blockA_energy (P F:Submodule ℂ E) (u:P):
    (⟪u,blockA (splitOccupied P F) u⟫_ℂ).re=‖nativeHalf P F (u:E)‖^2:=by
  rw [blockA_occupied,P.inner_orthogonalProjection_eq_of_mem_left,nativeHalf_plus_norm]
  rw [←F.inner_orthogonalProjection_eq_of_mem_right (F.orthogonalProjection (u:E)) (u:E)]
  change RCLike.re ⟪F.orthogonalProjection (u:E),F.orthogonalProjection (u:E)⟫_ℂ=‖(F.orthogonalProjection (u:E):E)‖^2
  rw [←norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

theorem blockD_complement_energy (P F:Submodule ℂ E) (u:Pᗮ):
    (⟪u,(LinearMap.id-blockD (splitOccupied P F):Pᗮ→ₗ[ℂ]Pᗮ) u⟫_ℂ).re=‖nativeHalf P F (u:E)‖^2:=by
  change (⟪u,u-blockD (splitOccupied P F) u⟫_ℂ).re=_
  rw [inner_sub_right,blockD_occupied,Pᗮ.inner_orthogonalProjection_eq_of_mem_left,nativeHalf_minus_norm]
  change (⟪(u:E),(u:E)⟫_ℂ-⟪(u:E),(F.orthogonalProjection (u:E):E)⟫_ℂ).re=_
  rw [←inner_sub_right,←F.orthogonalProjection_orthogonal_val]
  rw [←Fᗮ.inner_orthogonalProjection_eq_of_mem_right (Fᗮ.orthogonalProjection (u:E)) (u:E)]
  change RCLike.re ⟪Fᗮ.orthogonalProjection (u:E),Fᗮ.orthogonalProjection (u:E)⟫_ℂ=‖(Fᗮ.orthogonalProjection (u:E):E)‖^2
  rw [←norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

/-- Actual chiral energies of the same occupied half-overlap. The
literal opposite norm gap implies the preferred complement gap. -/
theorem nativeHalf_preferred_gap (P F:Submodule ℂ E) (c:ℝ) (hc:0≤c) (hc1:c≤1)
    (hOpp:∀ u:Pᗮ,c*‖u‖≤‖nativeHalf P F (u:E)‖)
    (u:P) (hu:u∈(LinearMap.ker (blockA (splitOccupied P F)))ᗮ):
    c*‖u‖≤‖nativeHalf P F (u:E)‖:=by
  have h:=preferred_kernel_complement_gap (splitOccupied P F) (splitOccupied_idempotent P F)
    (blockA_symmetric P F) c hc hc1 (fun v=>by
      rw [blockD_complement_energy]
      have hb:=pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg v)) (hOpp v) 2
      simpa only [mul_pow] using hb) u hu
  rw [blockA_energy] at h
  have hn:0≤c*‖u‖:=mul_nonneg hc (norm_nonneg _)
  nlinarith [norm_nonneg (nativeHalf P F (u:E))]

end
end XuGap.NativeGWBlockBinding947
#print axioms XuGap.NativeGWBlockBinding947.blockA_energy
#print axioms XuGap.NativeGWBlockBinding947.blockD_complement_energy
#print axioms XuGap.NativeGWBlockBinding947.nativeHalf_preferred_gap