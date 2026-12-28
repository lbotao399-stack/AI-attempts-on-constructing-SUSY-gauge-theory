import XuGap.MagneticLandauFubini947
namespace XuGap.MagneticKernelProjection947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal

variable {X I:Type*} [MeasurableSpace X] [Fintype I]
variable (μ:Measure X)

def kernelProj (ψ:I→X→ℂ) (f:X→ℂ) (x:X) : ℂ :=
  ∑ i, ψ i x*(∫ t,star (ψ i t)*f t ∂μ)

def hilbProj (b:I→Lp ℂ 2 μ) (u:Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ∑ i, ⟪b i,u⟫_ℂ • b i

/-- The actual integral coefficient in each finite magnetic projection
is exactly its L² inner product, not an extra source normalization. -/
theorem coefficient_inner (ψ f:X→ℂ) (hψ:MemLp ψ 2 μ) (hf:MemLp f 2 μ) :
    ⟪hψ.toLp ψ,hf.toLp f⟫_ℂ=(∫ x,star (ψ x)*f x ∂μ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hψ.coeFn_toLp,hf.coeFn_toLp] with x hx hy
  rw [hx,hy,RCLike.inner_apply']
  rfl

theorem kernelProj_memLp (ψ:I→X→ℂ) (f:X→ℂ) (hψ:∀ i,MemLp (ψ i) 2 μ) :
    MemLp (kernelProj μ ψ f) 2 μ := by
  have hi (i:I) : MemLp (fun x=>ψ i x*(∫ t,star (ψ i t)*f t ∂μ)) 2 μ :=
    (by
      have he : (fun x=>ψ i x*(∫ t,star (ψ i t)*f t ∂μ)) =
          (∫ t,star (ψ i t)*f t ∂μ) • ψ i := by
        funext x
        change _=(∫ t,star (ψ i t)*f t ∂μ)*ψ i x
        ring
      rw [he]
      exact (hψ i).const_smul _)
  unfold kernelProj
  exact memLp_finset_sum _ (fun i _=>hi i)

theorem kernelProj_toLp (ψ:I→X→ℂ) (f:X→ℂ) (hψ:∀ i,MemLp (ψ i) 2 μ) (hf:MemLp f 2 μ) :
    (kernelProj_memLp μ ψ f hψ).toLp (kernelProj μ ψ f)=
      hilbProj μ (fun i=>(hψ i).toLp (ψ i)) (hf.toLp f) := by
  apply Lp.ext
  have hco (i:I) : ∀ᵐ x ∂μ, ((hψ i).toLp (ψ i)) x=ψ i x := (hψ i).coeFn_toLp
  have hsum : ∀ᵐ x ∂μ, ∀ i, ((hψ i).toLp (ψ i)) x=ψ i x := ae_all_iff.mpr hco
  classical
  let A (i:I) : Lp ℂ 2 μ := ⟪(hψ i).toLp (ψ i),hf.toLp f⟫_ℂ • (hψ i).toLp (ψ i)
  have hsumS (s:Finset I) : ∀ᵐ x ∂μ, (∑ i ∈ s,A i) x=∑ i ∈ s,A i x := by
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=μ)] with x hx
      simpa only [Finset.sum_empty] using hx
    | insert i s hi ih =>
      filter_upwards [Lp.coeFn_add (A i) (∑ j ∈ s,A j),ih] with x hx hy
      simp only [Finset.sum_insert hi]
      rw [hx]
      change A i x+(∑ j ∈ s,A j) x=_
      rw [hy]
  have hsum' := hsumS Finset.univ
  have hmul (i:I) := Lp.coeFn_smul (⟪(hψ i).toLp (ψ i),hf.toLp f⟫_ℂ) ((hψ i).toLp (ψ i))
  have hmul' := ae_all_iff.mpr hmul
  filter_upwards [(kernelProj_memLp μ ψ f hψ).coeFn_toLp,hsum,hsum',hmul'] with x hx hb hs hc
  unfold hilbProj
  change _ = (∑ i,A i) x
  rw [hx,hs]
  unfold kernelProj
  apply Finset.sum_congr rfl
  intro i hi
  unfold A
  rw [hc i]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hb i,coefficient_inner μ]
  ring

/-- Exact finite Hilbert projection has no additional normalizing
factor. This is the orthogonality used by the partial slice kernels. -/
theorem hilbProj_orth (b:I→Lp ℂ 2 μ) (hb:Orthonormal ℂ b) (f g:Lp ℂ 2 μ) :
    ⟪f-hilbProj μ b f,hilbProj μ b g⟫_ℂ=0 := by
  classical
  unfold hilbProj
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [inner_smul_right,inner_sub_left,sum_inner]
  simp_rw [inner_smul_left]
  have horth := (orthonormal_iff_ite.mp hb)
  rw [Finset.sum_eq_single i]
  · rw [horth i i,if_pos rfl,mul_one,inner_conj_symm,sub_self,mul_zero]
  · intro j hj hji
    rw [horth j i,if_neg hji,mul_zero]
  · simp

/-- Slice inequality for two arbitrary L² inputs. It is the partial
projection estimate applied later to f and the other-plane projection. -/
theorem hilbProj_two_input_bound (b:I→Lp ℂ 2 μ) (hb:Orthonormal ℂ b) (f g:Lp ℂ 2 μ) :
    ‖f-hilbProj μ b g‖^2≤‖f-hilbProj μ b f‖^2+‖f-g‖^2 := by
  have hlin : hilbProj μ b (f-g)=hilbProj μ b f-hilbProj μ b g := by
    unfold hilbProj
    simp only [inner_sub_right,sub_smul,Finset.sum_sub_distrib]
  have ho := hilbProj_orth μ b hb f (f-g)
  have hc := hilbProj_orth μ b hb (f-g) (f-g)
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (f-hilbProj μ b f) (hilbProj μ b (f-g)) ho
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (f-g-hilbProj μ b (f-g)) (hilbProj μ b (f-g)) hc
  rw [show f-hilbProj μ b f+hilbProj μ b (f-g)=f-hilbProj μ b g by rw [hlin]; abel] at h1
  rw [show f-g-hilbProj μ b (f-g)+hilbProj μ b (f-g)=f-g by abel] at h2
  linarith [sq_nonneg ‖f-g-hilbProj μ b (f-g)‖]

private theorem lp_integral_sq (f:X→ℂ) (hf:MemLp f 2 μ) :
    ‖hf.toLp f‖^2=∫ x,‖f x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

/-- The finite kernel inequality now in the actual slice integral; all
three terms have their genuine ordinary L² norm and same measure. -/
theorem slice_kernel_two_input_bound (ψ:I→X→ℂ) (hψ:∀ i,MemLp (ψ i) 2 μ)
    (hb:Orthonormal ℂ (fun i=>(hψ i).toLp (ψ i)))
    (f g:X→ℂ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) :
    (∫ x,‖f x-kernelProj μ ψ g x‖^2 ∂μ) ≤
      (∫ x,‖f x-kernelProj μ ψ f x‖^2 ∂μ)+(∫ x,‖f x-g x‖^2 ∂μ) := by
  have h := hilbProj_two_input_bound μ (fun i=>(hψ i).toLp (ψ i)) hb (hf.toLp f) (hg.toLp g)
  have hPg:=kernelProj_memLp μ ψ g hψ
  have hPf:=kernelProj_memLp μ ψ f hψ
  rw [←kernelProj_toLp μ ψ g hψ hg,←kernelProj_toLp μ ψ f hψ hf,
    ←MemLp.toLp_sub hf hPg,←MemLp.toLp_sub hf hPf,←MemLp.toLp_sub hf hg] at h
  rw [lp_integral_sq,lp_integral_sq,lp_integral_sq] at h
  exact h

end
end XuGap.MagneticKernelProjection947
#print axioms XuGap.MagneticKernelProjection947.coefficient_inner
#print axioms XuGap.MagneticKernelProjection947.kernelProj_memLp
#print axioms XuGap.MagneticKernelProjection947.kernelProj_toLp
#print axioms XuGap.MagneticKernelProjection947.hilbProj_orth
#print axioms XuGap.MagneticKernelProjection947.hilbProj_two_input_bound

#print axioms XuGap.MagneticKernelProjection947.slice_kernel_two_input_bound
