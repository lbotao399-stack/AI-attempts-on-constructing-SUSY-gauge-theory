import PairObserver.Eigen

/-! The compressed kinetic equation can be written without dividing by the overlap defect. Mass and kinetic energy then add in quadrature. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
  {D : Matrix ι ι ℂ} {B : Matrix α ι ℂ} {x z : vec ι} {m : ℝ}

def compressed (D : Matrix ι ι ℂ) (B : Matrix α ι ℂ) (x z : vec ι) :=
  act B x = 0 ∧ ∃ w : vec α, act D x = act (1-D) (z + act Bᴴ w)

theorem circle_form (r : D + Dᴴ = (2:ℂ) • (Dᴴ * D)) (v : vec ι) :
    (⟪v,act D v⟫_ℂ).re = ‖act D v‖^2 := by
  have e := congrArg (fun A => ⟪v,act A v⟫_ℂ) r
  dsimp only at e
  have d : act (D+Dᴴ) v = act D v + act Dᴴ v := by simp [act]
  rw [d,inner_add_right,← pull D,scaled_action,compose,inner_smul_right,← pull D,
    ← cast_square] at e
  have w : (⟪act D v,v⟫_ℂ).re = (⟪v,act D v⟫_ℂ).re := inner_re_symm (𝕜:=ℂ) (act D v) v
  have q := congrArg Complex.re e
  simp only [Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    Complex.ofReal_re,Complex.ofReal_im] at q
  linarith

theorem orthogonal (r : D + Dᴴ = (2:ℂ) • (Dᴴ * D))
    (h : compressed D B x z) : (⟪x,z⟫_ℂ).re = 0 := by
  obtain ⟨e,w,f⟩ := h
  let y := z + act Bᴴ w
  have c : act D (x+y) = y := by
    change act D x = act (1-D) y at f
    rw [act_diff,unit_act] at f
    rw [act_add,f,sub_add_cancel]
  have b := circle_form r (x+y)
  rw [c,inner_add_left,← cast_square,Complex.add_re,Complex.ofReal_re] at b
  have a : ⟪x,act Bᴴ w⟫_ℂ = 0 := by
    unfold act
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    change ⟪act B x,w⟫_ℂ = 0
    rw [e, inner_zero_left]
  have t : ⟪x,y⟫_ℂ = ⟪x,z⟫_ℂ := by rw [show y = z + act Bᴴ w from rfl,inner_add_right,a,add_zero]
  rw [t] at b
  linarith

theorem mass_energy (r : D + Dᴴ = (2:ℂ) • (Dᴴ * D))
    (h : compressed D B x z) (m : ℝ) :
    ‖(m:ℂ) • x + z‖^2 = m^2 * ‖x‖^2 + ‖z‖^2 := by
  have a : RCLike.re ⟪(m:ℂ) • x,z⟫_ℂ = 0 := by
    change (⟪(m:ℂ) • x,z⟫_ℂ).re = 0
    rw [inner_smul_left]
    rw [show (starRingEnd ℂ) (m:ℂ) = m by simp,Complex.mul_re,
      Complex.ofReal_im,orthogonal r h]
    ring
  rw [norm_add_sq (𝕜:=ℂ),a,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem mass_shift (h : compressed D B x z) (m : ℝ) :
    constrained D (D + (m:ℂ) • (1-D)) B x ((m:ℂ) • x + z) := by
  obtain ⟨a,w,b⟩ := h
  refine ⟨a,w,?_⟩
  have v : act (D + (m:ℂ) • (1-D)) x = act D x + (m:ℂ) • act (1-D) x := by
    simp only [act,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  rw [v,b,add_assoc]
  simp only [act,map_add,map_smul]
  exact add_comm _ _

#print axioms PairObserver.compressed
#print axioms PairObserver.circle_form
#print axioms PairObserver.orthogonal
#print axioms PairObserver.mass_energy
#print axioms PairObserver.mass_shift

end PairObserver
end
