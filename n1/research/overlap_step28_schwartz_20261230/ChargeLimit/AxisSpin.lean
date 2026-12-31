import ChargeLimit.SpatialChart

/-! A concrete family of spin lifts rotating the third spatial
direction, with the signs of the target hat matrix. -/
noncomputable section
open Paper Complex Matrix
namespace ChargeLimit.Rotation
open Physical Physical.Frames Wedge

def polar (r t : ℝ) : X := WithLp.toLp 2 ![0,0,r,t]

lemma polar_axis : polar 0 1 = axis := by
  ext i
  fin_cases i <;> simp [polar,axis]

def lift (a u v : ℝ) (hn : a^2+u^2+v^2=1) : Spin :=
  ⟨!![(a:ℂ),-(u:ℂ)+I*v;(u:ℂ)+I*v,(a:ℂ)],by
    have h : (a:ℂ)^2+(u:ℂ)^2+(v:ℂ)^2=1 := by exact_mod_cast hn
    simp [det_fin_two]
    linear_combination h - (v:ℂ)^2 * I_sq⟩

lemma lift_polar {a u v : ℝ} (hn : a^2+u^2+v^2=1) (r t : ℝ) :
    L (lift a u v hn) (polar r t) = WithLp.toLp 2 ![2*r*a*u,2*r*a*v,r*(a^2-u^2-v^2),t] := by
  suffices h : L (lift a u v hn) (polar r t) =
      WithLp.toLp 2 ![2*r*a*u,2*r*a*v,r*(a^2-u^2-v^2),t*(a^2+u^2+v^2)] by
    simpa only [hn,mul_one] using h
  apply WithLp.ofLp_injective
  apply hat_injective
  rw [L_apply,test_lorentz,hat_form,hat_form]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lift,polar,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> rw [I_sq] <;> ring

lemma lift_spatial {a u v : ℝ} (hn : a^2+u^2+v^2=1) : SpatialSpin (lift a u v hn) := by
  rw [SpatialSpin,← polar_axis,lift_polar]
  simp [polar]

end ChargeLimit.Rotation
