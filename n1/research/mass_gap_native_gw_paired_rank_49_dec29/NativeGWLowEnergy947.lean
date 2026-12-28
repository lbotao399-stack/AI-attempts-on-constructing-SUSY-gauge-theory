import XuGap.NativeGWLowRoster947
namespace XuGap.NativeGWLowEnergy947
noncomputable section
open scoped BigOperators InnerProductSpace
open XuGap.NativeGWPairEigenspace947 XuGap.NativeGWLowRoster947
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

abbrev dim (E:Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]:=Module.finrank ℂ E

def eigenSet (A:E→ₗ[ℂ]E) (hA:A.IsSymmetric):Finset ℂ:=by
  classical
  exact Finset.univ.image (fun i:Fin (dim E)=>(hA.eigenvalues rfl i:ℂ))

theorem eigenvalue_in_set (A:E→ₗ[ℂ]E) (hA:A.IsSymmetric) (i:Fin (dim E)):
    (hA.eigenvalues rfl i:ℂ)∈eigenSet A hA:=by
  classical
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem eigen_set_real (A:E→ₗ[ℂ]E) (hA:A.IsSymmetric) (l:ℂ) (hl:l∈eigenSet A hA):l.im=0:=by
  classical
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hl
  simp

theorem basis_energy (A:E→ₗ[ℂ]E) (hA:A.IsSymmetric) (u:E):
    (⟪u,A u⟫_ℂ).re=∑ i:Fin (dim E),hA.eigenvalues rfl i*‖(hA.eigenvectorBasis rfl).repr u i‖^2:=by
  let b:=hA.eigenvectorBasis (rfl:Module.finrank ℂ E=dim E)
  let l:=hA.eigenvalues (rfl:Module.finrank ℂ E=dim E)
  have hdiag (i:Fin (dim E)):b.repr (A u) i=(l i:ℂ)*b.repr u i:=hA.eigenvectorBasis_apply_self_apply rfl u i
  change (⟪u,A u⟫_ℂ).re=∑ i:Fin (dim E),l i*‖b.repr u i‖^2
  rw [←b.repr.inner_map_map u (A u),PiLp.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hdiag]
  change (⟪b.repr u i,(l i:ℂ) • b.repr u i⟫_ℂ).re=_
  rw [inner_smul_right]
  change RCLike.re ((RCLike.ofReal (l i):ℂ)*⟪b.repr u i,b.repr u i⟫_ℂ)=_
  rw [RCLike.mul_re,RCLike.ofReal_re,RCLike.ofReal_im,zero_mul,sub_zero,←norm_sq_eq_re_inner]

/-- A low-roster member has zero coefficient on every excluded
basis eigenvalue. Orthogonality comes from the actual selfadjoint
matrix, not a fitted basis. -/
theorem roster_coord_zero (A:E→ₗ[ℂ]E) (hA:A.IsSymmetric) (S:Finset ℂ)
    (u:E) (hu:u∈roster A S) (i:Fin (dim E)) (hi:(hA.eigenvalues rfl i:ℂ)∉S):
    (hA.eigenvectorBasis rfl).repr u i=0:=by
  let b:=hA.eigenvectorBasis (rfl:Module.finrank ℂ E=dim E)
  let l:=hA.eigenvalues (rfl:Module.finrank ℂ E=dim E)
  have hb:b i∈Module.End.eigenspace A (l i:ℂ):=(hA.hasEigenvector_eigenvectorBasis rfl i).1
  have hS:roster A S≤(ℂ ∙ b i)ᗮ:=by
    unfold roster
    apply iSup_le
    intro m v hv
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have hm:v∈Module.End.eigenspace A m.1:=by rwa [eig_eq_eigenspace] at hv
    have hne:(l i:ℂ)≠m.1:=fun he=>hi (he ▸ m.2)
    exact hA.orthogonalFamily_eigenspaces hne ⟨b i,hb⟩ ⟨v,hm⟩
  change b.repr u i=0
  rw [b.repr_apply_apply]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hS hu)

theorem roster_complement_coord_zero (A:E→ₗ[ℂ]E) (hA:A.IsSymmetric) (S:Finset ℂ)
    (u:E) (hu:u∈(roster A S)ᗮ) (i:Fin (dim E)) (hi:(hA.eigenvalues rfl i:ℂ)∈S):
    (hA.eigenvectorBasis rfl).repr u i=0:=by
  let b:=hA.eigenvectorBasis (rfl:Module.finrank ℂ E=dim E)
  let l:=hA.eigenvalues (rfl:Module.finrank ℂ E=dim E)
  have hb:b i∈eig A (l i:ℂ):=(eig_mem _ _ _).mpr (hA.apply_eigenvectorBasis rfl i)
  have hmem:b i∈roster A S:=le_iSup (fun m:S=>eig A m.1) ⟨l i,hi⟩ hb
  change b.repr u i=0
  rw [b.repr_apply_apply]
  exact Submodule.inner_right_of_mem_orthogonal hmem hu

/-- Both low and high estimates for the same true distinct eigenvalue
roster. The caller includes all eigenvalues at or below the threshold
and no above-threshold values. -/
theorem roster_energy_bounds (A:E→ₗ[ℂ]E) (hA:A.IsSymmetric) (S:Finset ℂ) (rho:ℝ)
    (hLow:∀ i:Fin (dim E),(hA.eigenvalues rfl i:ℂ)∈S → hA.eigenvalues rfl i≤rho)
    (hHigh:∀ i:Fin (dim E),(hA.eigenvalues rfl i:ℂ)∉S → rho≤hA.eigenvalues rfl i):
    (∀ u∈roster A S,(⟪u,A u⟫_ℂ).re≤rho*‖u‖^2) ∧
    (∀ u∈(roster A S)ᗮ,rho*‖u‖^2≤(⟪u,A u⟫_ℂ).re):=by
  let b:=hA.eigenvectorBasis (rfl:Module.finrank ℂ E=dim E)
  have hnorm (u:E):‖u‖^2=∑ i:Fin (dim E),‖b.repr u i‖^2:=by
    rw [←b.repr.norm_map u,PiLp.norm_sq_eq_of_L2]
  constructor
  · intro u hu
    rw [basis_energy A hA u,hnorm u,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hm:(hA.eigenvalues rfl i:ℂ)∈S
    · exact mul_le_mul_of_nonneg_right (hLow i hm) (sq_nonneg _)
    · have hz:=roster_coord_zero A hA S u hu i hm
      change b.repr u i=0 at hz
      change _*‖b.repr u i‖^2≤_*‖b.repr u i‖^2
      rw [hz]
      simp
  · intro u hu
    rw [basis_energy A hA u,hnorm u,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hm:(hA.eigenvalues rfl i:ℂ)∈S
    · have hz:=roster_complement_coord_zero A hA S u hu i hm
      change b.repr u i=0 at hz
      change _*‖b.repr u i‖^2≤_*‖b.repr u i‖^2
      rw [hz]
      simp
    · exact mul_le_mul_of_nonneg_right (hHigh i hm) (sq_nonneg _)

end
end XuGap.NativeGWLowEnergy947
#print axioms XuGap.NativeGWLowEnergy947.eigenvalue_in_set
#print axioms XuGap.NativeGWLowEnergy947.eigen_set_real
#print axioms XuGap.NativeGWLowEnergy947.basis_energy
#print axioms XuGap.NativeGWLowEnergy947.roster_coord_zero
#print axioms XuGap.NativeGWLowEnergy947.roster_complement_coord_zero
#print axioms XuGap.NativeGWLowEnergy947.roster_energy_bounds