import ChargeLimit.AxisSpin

/-! Every spatial direction is reached by an explicit lift. The
south pole and zero radius require no choice of local section. -/
noncomputable section
open Paper
namespace ChargeLimit.Rotation
open Physical Physical.Frames

lemma direction {r x y z : ℝ} (hr : 0 ≤ r) (hs : r^2 = x^2+y^2+z^2) :
    ∃ a u v : ℝ, a^2+u^2+v^2=1 ∧ 2*r*a*u=x ∧ 2*r*a*v=y ∧ r*(a^2-u^2-v^2)=z := by
  by_cases hp : 0 < r+z
  · have hj : 0 < r := hr.lt_of_ne (by intro h; subst r; nlinarith [sq_pos_of_pos hp])
    let d := Real.sqrt (2*r*(r+z))
    have hd : 0 < d := Real.sqrt_pos_of_pos (by positivity)
    have he : d^2 = 2*r*(r+z) := Real.sq_sqrt (by positivity)
    refine ⟨(r+z)/d,x/d,y/d,?_ ,?_,?_,?_⟩
    · field_simp
      nlinarith
    · field_simp
      linear_combination -x*he
    · field_simp
      linear_combination -y*he
    · field_simp
      linear_combination r*hs - z*he
  have ha : r+z=0 := by nlinarith
  have hx : x=0 := by nlinarith [congrArg (· ^ 2) (show z = -r by linarith)]
  have hy : y=0 := by nlinarith [congrArg (· ^ 2) (show z = -r by linarith)]
  exact ⟨0,1,0,by norm_num,by simp [hx],by simp [hy],by linarith⟩

def radius (x : X) : ℝ := Real.sqrt ((x 0)^2+(x 1)^2+(x 2)^2)

lemma radius_nonneg (x : X) : 0 ≤ radius x := Real.sqrt_nonneg _

lemma radius_sq (x : X) : radius x ^ 2 = (x 0)^2+(x 1)^2+(x 2)^2 :=
  Real.sq_sqrt (by positivity)

lemma form_radius (x : X) : lorentzForm x x = (x 3)^2 - radius x ^ 2 := by
  rw [radius_sq]
  simp [lorentzForm,metric,Fin.sum_univ_four]
  ring

lemma polar_reach (x : X) : ∃ B : Spin, SpatialSpin B ∧ L B (polar (radius x) (x 3)) = x := by
  obtain ⟨a,u,v,hn,hx,hy,hz⟩ := direction (radius_nonneg x) (radius_sq x)
  refine ⟨lift a u v hn,lift_spatial hn,?_⟩
  rw [lift_polar,hx,hy,hz]
  ext i
  fin_cases i <;> rfl

end ChargeLimit.Rotation
