import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace XuGap.NativePairTwoVectorBessel947
noncomputable section
open scoped InnerProductSpace BigOperators
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The actual local paired off-diagonal block bound. No
orthogonality between different quaternionic lines is assumed
sitewise; only within each literal antiunitary pair. -/
theorem two_vector_bessel (u v w:V) (horth:⟪v,w⟫_ℂ=0) (hn:‖w‖=‖v‖):
    ‖⟪u,v⟫_ℂ‖^2+‖⟪u,w⟫_ℂ‖^2≤‖u‖^2*‖v‖^2:=by
  by_cases hv:v=0
  · have hw:w=0:=norm_eq_zero.mp (by rw [hn,hv,norm_zero])
    simp [hv,hw]
  let c:ℂ:=(‖v‖:ℂ)⁻¹
  have hp:0<‖v‖:=norm_pos_iff.mpr hv
  have hc:‖c‖=‖v‖⁻¹:=by unfold c;rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.le]
  have hv1:‖c • v‖=1:=by rw [norm_smul,hc,inv_mul_cancel₀ hp.ne']
  have hw1:‖c • w‖=1:=by rw [norm_smul,hc,hn,inv_mul_cancel₀ hp.ne']
  have hcross:⟪c • v,c • w⟫_ℂ=0:=by rw [inner_smul_left,inner_smul_right,horth,mul_zero,mul_zero]
  let e:Fin 2→V:=![c • v,c • w]
  have ho:Orthonormal ℂ e:=by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [e,inner_self_eq_norm_sq_to_K,hv1]
    · simp [e,hcross]
    · simp [e,inner_eq_zero_symm.mp hcross]
    · simp [e,inner_self_eq_norm_sq_to_K,hw1]
  have hB:=ho.sum_inner_products_le (s:=Finset.univ) u
  simp only [Fin.sum_univ_two,e,Matrix.cons_val_zero,Matrix.cons_val_one,
    inner_smul_left,norm_mul,RCLike.norm_conj,hc] at hB
  have h1:‖⟪v,u⟫_ℂ‖=‖⟪u,v⟫_ℂ‖:=norm_inner_symm v u
  have h2:‖⟪w,u⟫_ℂ‖=‖⟪u,w⟫_ℂ‖:=norm_inner_symm w u
  rw [h1,h2] at hB
  calc
    _=((‖v‖⁻¹*‖⟪u,v⟫_ℂ‖)^2+(‖v‖⁻¹*‖⟪u,w⟫_ℂ‖)^2)*‖v‖^2:=by
      field_simp [hp.ne']
    _≤_:=mul_le_mul_of_nonneg_right hB (sq_nonneg _)

end
end XuGap.NativePairTwoVectorBessel947
#print axioms XuGap.NativePairTwoVectorBessel947.two_vector_bessel
