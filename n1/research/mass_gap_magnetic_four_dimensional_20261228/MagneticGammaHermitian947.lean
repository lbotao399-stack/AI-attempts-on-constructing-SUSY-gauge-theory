import XuGap.MagneticDiracSpinEnergy947
namespace XuGap.MagneticGammaHermitian947
noncomputable section
open XuGap.MagneticSpin947
open scoped InnerProductSpace BigOperators
local notation "⟪" x ", " y "⟫" => @inner ℂ Spin _ x y

theorem gamma_add (i:Fin 4) (v w:Spin) : gamma i (v+w)=gamma i v+gamma i w := by
  apply PiLp.ext
  intro k
  fin_cases i <;> fin_cases k
  · change v 2+w 2 = v 2+w 2
    ring
  · change v 3+w 3 = v 3+w 3
    ring
  · change v 0+w 0 = v 0+w 0
    ring
  · change v 1+w 1 = v 1+w 1
    ring
  · change (-Complex.I)*(v 2+w 2) = (-Complex.I)*(v 2)+(-Complex.I)*(w 2)
    ring
  · change (-Complex.I)*(v 3+w 3) = (-Complex.I)*(v 3)+(-Complex.I)*(w 3)
    ring
  · change (Complex.I)*(v 0+w 0) = (Complex.I)*(v 0)+(Complex.I)*(w 0)
    ring
  · change (Complex.I)*(v 1+w 1) = (Complex.I)*(v 1)+(Complex.I)*(w 1)
    ring
  · change v 1+w 1 = v 1+w 1
    ring
  · change v 0+w 0 = v 0+w 0
    ring
  · change -(v 3+w 3) = -(v 3)+-(w 3)
    ring
  · change -(v 2+w 2) = -(v 2)+-(w 2)
    ring
  · change (-Complex.I)*(v 1+w 1) = (-Complex.I)*(v 1)+(-Complex.I)*(w 1)
    ring
  · change (Complex.I)*(v 0+w 0) = (Complex.I)*(v 0)+(Complex.I)*(w 0)
    ring
  · change (Complex.I)*(v 3+w 3) = (Complex.I)*(v 3)+(Complex.I)*(w 3)
    ring
  · change (-Complex.I)*(v 2+w 2) = (-Complex.I)*(v 2)+(-Complex.I)*(w 2)
    ring

theorem gamma_smul (i:Fin 4) (c:ℂ) (v:Spin) : gamma i (c • v)=c • gamma i v := by
  apply PiLp.ext
  intro k
  fin_cases i <;> fin_cases k
  · change c*v 2 = c*(v 2)
    ring
  · change c*v 3 = c*(v 3)
    ring
  · change c*v 0 = c*(v 0)
    ring
  · change c*v 1 = c*(v 1)
    ring
  · change (-Complex.I)*(c*v 2) = c*((-Complex.I)*(v 2))
    ring
  · change (-Complex.I)*(c*v 3) = c*((-Complex.I)*(v 3))
    ring
  · change (Complex.I)*(c*v 0) = c*((Complex.I)*(v 0))
    ring
  · change (Complex.I)*(c*v 1) = c*((Complex.I)*(v 1))
    ring
  · change c*v 1 = c*(v 1)
    ring
  · change c*v 0 = c*(v 0)
    ring
  · change -(c*v 3) = c*(-(v 3))
    ring
  · change -(c*v 2) = c*(-(v 2))
    ring
  · change (-Complex.I)*(c*v 1) = c*((-Complex.I)*(v 1))
    ring
  · change (Complex.I)*(c*v 0) = c*((Complex.I)*(v 0))
    ring
  · change (Complex.I)*(c*v 3) = c*((Complex.I)*(v 3))
    ring
  · change (-Complex.I)*(c*v 2) = c*((-Complex.I)*(v 2))
    ring

theorem gamma_sq (i:Fin 4) (v:Spin) : gamma i (gamma i v)=v := by
  apply PiLp.ext
  intro k
  fin_cases i <;> fin_cases k
  · change v 0=v 0
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change v 1=v 1
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change v 2=v 2
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change v 3=v 3
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change (-Complex.I)*((Complex.I)*(v 0))=v 0
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change (-Complex.I)*((Complex.I)*(v 1))=v 1
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change (Complex.I)*((-Complex.I)*(v 2))=v 2
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change (Complex.I)*((-Complex.I)*(v 3))=v 3
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change v 0=v 0
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change v 1=v 1
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change -(-(v 2))=v 2
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change -(-(v 3))=v 3
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change (-Complex.I)*((Complex.I)*(v 0))=v 0
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change (Complex.I)*((-Complex.I)*(v 1))=v 1
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change (Complex.I)*((-Complex.I)*(v 2))=v 2
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]
  · change (-Complex.I)*((Complex.I)*(v 3))=v 3
    simp only [←mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul]

theorem gamma_norm (i:Fin 4) (v:Spin) : ‖gamma i v‖=‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  fin_cases i <;> simp only [Fin.sum_univ_four]
  · change ‖v 2‖^2+‖v 3‖^2+‖v 0‖^2+‖v 1‖^2 = ‖v 0‖^2+‖v 1‖^2+‖v 2‖^2+‖v 3‖^2
    simp only [norm_mul,norm_neg,Complex.norm_I,one_mul]
    ring_nf
  · change ‖(-Complex.I)*(v 2)‖^2+‖(-Complex.I)*(v 3)‖^2+‖(Complex.I)*(v 0)‖^2+‖(Complex.I)*(v 1)‖^2 = ‖v 0‖^2+‖v 1‖^2+‖v 2‖^2+‖v 3‖^2
    simp only [norm_mul,norm_neg,Complex.norm_I,one_mul]
    ring_nf
  · change ‖v 1‖^2+‖v 0‖^2+‖-(v 3)‖^2+‖-(v 2)‖^2 = ‖v 0‖^2+‖v 1‖^2+‖v 2‖^2+‖v 3‖^2
    simp only [norm_mul,norm_neg,Complex.norm_I,one_mul]
    ring_nf
  · change ‖(-Complex.I)*(v 1)‖^2+‖(Complex.I)*(v 0)‖^2+‖(Complex.I)*(v 3)‖^2+‖(-Complex.I)*(v 2)‖^2 = ‖v 0‖^2+‖v 1‖^2+‖v 2‖^2+‖v 3‖^2
    simp only [norm_mul,norm_neg,Complex.norm_I,one_mul]
    ring_nf
def gammaLI (i:Fin 4) : Spin→ₗᵢ[ℂ] Spin where
  toFun := gamma i
  map_add' := gamma_add i
  map_smul' := gamma_smul i
  norm_map' := gamma_norm i

/-- Exact original Euclidean Clifford Hermitian action, obtained from
its literal involutive isometry on the finite spin components. -/
theorem gamma_hermitian (i:Fin 4) (v w:Spin) :
    ⟪gamma i v,w⟫=⟪v,gamma i w⟫ := by
  calc
    _ = ⟪gamma i v,gamma i (gamma i w)⟫ := by rw [gamma_sq]
    _ = _ := (gammaLI i).inner_map_map _ _

def gammaCLM (i:Fin 4) : Spin→L[ℂ] Spin := (gammaLI i).toContinuousLinearMap

theorem gammaCLM_apply (i:Fin 4) (v:Spin) : gammaCLM i v=gamma i v := rfl

end
end XuGap.MagneticGammaHermitian947
#print axioms XuGap.MagneticGammaHermitian947.gamma_add
#print axioms XuGap.MagneticGammaHermitian947.gamma_smul
#print axioms XuGap.MagneticGammaHermitian947.gamma_sq
#print axioms XuGap.MagneticGammaHermitian947.gamma_norm
#print axioms XuGap.MagneticGammaHermitian947.gammaLI
#print axioms XuGap.MagneticGammaHermitian947.gamma_hermitian
#print axioms XuGap.MagneticGammaHermitian947.gammaCLM_apply
