import XuGap.NativeGWActualProjection947
import Mathlib.Analysis.InnerProductSpace.Spectrum
namespace XuGap.NativeGWPreferredGap947
noncomputable section
open scoped InnerProductSpace BigOperators
open XuGap.NativeGWPairEigenspace947 XuGap.NativeGWActualProjection947
variable {P Q:Type*}
 [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
 [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

theorem real_eigen_energy {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A:E→ₗ[ℂ]E) (l:ℝ) (u:E) (h:A u=(l:ℂ) • u):
    (⟪u,A u⟫_ℂ).re=l*‖u‖^2:=by
  rw [h,inner_smul_right]
  change RCLike.re ((RCLike.ofReal l:ℂ)*⟪u,u⟫_ℂ)=l*‖u‖^2
  rw [RCLike.mul_re,RCLike.ofReal_re,RCLike.ofReal_im,zero_mul,sub_zero,←norm_sq_eq_re_inner]

omit [FiniteDimensional ℂ P] in
/-- A nonzero plus energy cannot lie in the literal opposite gap,
because the actual occupied projection pairs every nonunit eigenvalue. -/
theorem preferred_eigen_gap (F:P×Q→ₗ[ℂ]P×Q) (hF:∀ w,F (F w)=F w)
    (c:ℝ) (hc:0≤c) (hc1:c≤1)
    (hOpp:∀ v:Q,c^2*‖v‖^2≤(⟪v,(LinearMap.id-blockD F:Q→ₗ[ℂ]Q) v⟫_ℂ).re)
    (l:ℝ) (u:P) (hu:u≠0) (h:blockA F u=(l:ℂ) • u):
    l=0 ∨ c^2≤l:=by
  by_cases hz:l=0
  · exact Or.inl hz
  right
  by_cases h1:l=1
  · rw [h1]
    nlinarith
  let a:eig (blockA F) (l:ℂ):=⟨u,(eig_mem _ _ _).mpr h⟩
  let pair:=actualPair F hF (l:ℂ) (by exact_mod_cast hz) (by exact_mod_cast h1)
  let v:=pair a
  have hav:a≠0:=by intro he;apply hu; exact congrArg Subtype.val he
  have hv:v≠0:=by intro he;apply hav;exact pair.injective (he.trans (map_zero pair).symm)
  have hv':(v:Q)≠0:=fun h=>hv (Subtype.ext h)
  have hpos:0<‖(v:Q)‖^2:=sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv')
  have he:=hOpp v.1
  rw [real_eigen_energy _ l v.1 ((eig_mem _ _ _).mp v.2)] at he
  exact le_of_mul_le_mul_right he hpos

/-- The opposite gap gives exactly the same lower quadratic energy
on the orthogonal complement of the preferred zero space. No
continuity argument about a varying kernel is needed. -/
theorem preferred_kernel_complement_gap (F:P×Q→ₗ[ℂ]P×Q)
    (hF:∀ w,F (F w)=F w) (hSym:(blockA F).IsSymmetric)
    (c:ℝ) (hc:0≤c) (hc1:c≤1)
    (hOpp:∀ v:Q,c^2*‖v‖^2≤(⟪v,(LinearMap.id-blockD F:Q→ₗ[ℂ]Q) v⟫_ℂ).re)
    (u:P) (hu:u∈(LinearMap.ker (blockA F))ᗮ):
    c^2*‖u‖^2≤(⟪u,blockA F u⟫_ℂ).re:=by
  let n:=Module.finrank ℂ P
  let b:=hSym.eigenvectorBasis (rfl:Module.finrank ℂ P=n)
  let l:=hSym.eigenvalues (rfl:Module.finrank ℂ P=n)
  have he (i:Fin n):blockA F (b i)=(l i:ℂ) • b i:=hSym.apply_eigenvectorBasis rfl i
  have hgap (i:Fin n):l i=0 ∨ c^2≤l i:=
    preferred_eigen_gap F hF c hc hc1 hOpp (l i) (b i) (b.toBasis.ne_zero i) (he i)
  have hz (i:Fin n) (hi:l i=0):b.repr u i=0:=by
    rw [b.repr_apply_apply]
    exact (Submodule.mem_orthogonal _ _).mp hu (b i) (LinearMap.mem_ker.mpr (by rw [he i,hi,Complex.ofReal_zero,zero_smul]))
  have hdiag (i:Fin n):b.repr (blockA F u) i=(l i:ℂ)*b.repr u i:=
    hSym.eigenvectorBasis_apply_self_apply rfl u i
  have hnorm:‖u‖^2=∑ i:Fin n,‖b.repr u i‖^2:=by
    rw [←b.repr.norm_map u,PiLp.norm_sq_eq_of_L2]
  have hinner:(⟪u,blockA F u⟫_ℂ).re=∑ i:Fin n,l i*‖b.repr u i‖^2:=by
    rw [←b.repr.inner_map_map u (blockA F u),PiLp.inner_apply,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hdiag i]
    change (⟪b.repr u i,(l i:ℂ) • b.repr u i⟫_ℂ).re=_
    rw [inner_smul_right]
    change RCLike.re ((RCLike.ofReal (l i):ℂ)*⟪b.repr u i,b.repr u i⟫_ℂ)=_
    rw [RCLike.mul_re,RCLike.ofReal_re,RCLike.ofReal_im,zero_mul,sub_zero,←norm_sq_eq_re_inner]
  rw [hnorm,hinner,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rcases hgap i with hz'|hg'
  · simp [hz i hz']
  · exact mul_le_mul_of_nonneg_right hg' (sq_nonneg _)

end
end XuGap.NativeGWPreferredGap947
#print axioms XuGap.NativeGWPreferredGap947.real_eigen_energy
#print axioms XuGap.NativeGWPreferredGap947.preferred_eigen_gap
#print axioms XuGap.NativeGWPreferredGap947.preferred_kernel_complement_gap