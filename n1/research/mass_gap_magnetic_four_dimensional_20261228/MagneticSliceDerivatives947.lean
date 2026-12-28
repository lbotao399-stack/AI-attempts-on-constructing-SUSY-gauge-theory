import XuGap.MagneticCoverCov947
namespace XuGap.MagneticSliceDerivatives947
noncomputable section
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticCrossSeam947 XuGap.MagneticPhysicalSeam947 XuGap.MagneticCoverDescent947 XuGap.MagneticCoverCov947
abbrev Rect := ℝ×UnitAddCircle

theorem desc_first_x_deriv (f:MagCoord→Spin) (hf:Differentiable ℝ f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x)
    (x:ℝ) (y:UnitAddCircle) (z:Rect) :
    HasDerivAt (fun t:ℝ=>descend f ((t,y),z)) (descend (pD 0 f) ((x,y),z)) x := by
  obtain ⟨a,_,ha⟩ := AddCircle.eq_coe_Ico y
  obtain ⟨b,_,hb⟩ := AddCircle.eq_coe_Ico z.2
  let p:MagCoord := ![0,a,z.1,b]
  have he (t:ℝ) : chart (p+t • e 0)=((t,y),z) := by
    simp [chart,p,e,Pi.single_apply,ha,hb]
  have h := descended_line_deriv f p 0 hf h1 h3 x
  have h1' := partial_periodic_y 0 1 f hf h1
  have h3' := partial_periodic_y 0 3 f hf h3
  rw [←descend_chart (pD 0 f) h1' h3'] at h
  simp_rw [he] at h
  exact h

theorem desc_first_y_deriv (f:MagCoord→Spin) (hf:Differentiable ℝ f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x)
    (x y:ℝ) (z:Rect) :
    HasDerivAt (fun t:ℝ=>descend f ((x,(t:UnitAddCircle)),z))
      (descend (pD 1 f) ((x,(y:UnitAddCircle)),z)) y := by
  obtain ⟨b,_,hb⟩ := AddCircle.eq_coe_Ico z.2
  let p:MagCoord := ![x,0,z.1,b]
  have he (t:ℝ) : chart (p+t • e 1)=((x,(t:UnitAddCircle)),z) := by
    simp [chart,p,e,Pi.single_apply,hb]
  have h := descended_line_deriv f p 1 hf h1 h3 y
  have h1' := partial_periodic_y 1 1 f hf h1
  have h3' := partial_periodic_y 1 3 f hf h3
  rw [←descend_chart (pD 1 f) h1' h3'] at h
  simp_rw [he] at h
  exact h

theorem desc_second_x_deriv (f:MagCoord→Spin) (hf:Differentiable ℝ f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x)
    (x:ℝ) (y:UnitAddCircle) (z:Rect) :
    HasDerivAt (fun t:ℝ=>descend f (z,(t,y))) (descend (pD 2 f) (z,(x,y))) x := by
  obtain ⟨a,_,ha⟩ := AddCircle.eq_coe_Ico y
  obtain ⟨b,_,hb⟩ := AddCircle.eq_coe_Ico z.2
  let p:MagCoord := ![z.1,b,0,a]
  have he (t:ℝ) : chart (p+t • e 2)=(z,(t,y)) := by
    simp [chart,p,e,Pi.single_apply,ha,hb]
  have h := descended_line_deriv f p 2 hf h1 h3 x
  have h1' := partial_periodic_y 2 1 f hf h1
  have h3' := partial_periodic_y 2 3 f hf h3
  rw [←descend_chart (pD 2 f) h1' h3'] at h
  simp_rw [he] at h
  exact h

theorem desc_second_y_deriv (f:MagCoord→Spin) (hf:Differentiable ℝ f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x)
    (x y:ℝ) (z:Rect) :
    HasDerivAt (fun t:ℝ=>descend f (z,(x,(t:UnitAddCircle))))
      (descend (pD 3 f) (z,(x,(y:UnitAddCircle)))) y := by
  obtain ⟨b,_,hb⟩ := AddCircle.eq_coe_Ico z.2
  let p:MagCoord := ![z.1,b,x,0]
  have he (t:ℝ) : chart (p+t • e 3)=(z,(x,(t:UnitAddCircle))) := by
    simp [chart,p,e,Pi.single_apply,hb]
  have h := descended_line_deriv f p 3 hf h1 h3 y
  have h1' := partial_periodic_y 3 1 f hf h1
  have h3' := partial_periodic_y 3 3 f hf h3
  rw [←descend_chart (pD 3 f) h1' h3'] at h
  simp_rw [he] at h
  exact h

/-- Same physical first-plane seam after quotient descent. -/
theorem desc_first_x_seam (m n:ℕ) (f:MagCoord→Spin)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x)
    (hs:∀ x,f (x+e 0)=phase m n 0 x • f x)
    (x:ℝ) (y:UnitAddCircle) (z:Rect) :
    descend f ((x+1,y),z)=fourier (m:ℤ) y • descend f ((x,y),z) := by
  obtain ⟨a,_,ha⟩ := AddCircle.eq_coe_Ico y
  obtain ⟨b,_,hb⟩ := AddCircle.eq_coe_Ico z.2
  let p:MagCoord := ![x,a,z.1,b]
  have he : chart p=((x,y),z) := by simp [chart,p,ha,hb]
  have he' : chart (p+e 0)=((x+1,y),z) := by simp [chart,p,e,Pi.single_apply,ha,hb]
  have hp : phase m n 0 p=fourier (m:ℤ) y := by simp [phase,p,ha]
  rw [←he',←he,descend_chart f h1 h3,descend_chart f h1 h3,hs,hp]

/-- Same physical second-plane seam after quotient descent. -/
theorem desc_second_x_seam (m n:ℕ) (f:MagCoord→Spin)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x)
    (hs:∀ x,f (x+e 2)=phase m n 2 x • f x)
    (x:ℝ) (y:UnitAddCircle) (z:Rect) :
    descend f (z,(x+1,y))=fourier (n:ℤ) y • descend f (z,(x,y)) := by
  obtain ⟨a,_,ha⟩ := AddCircle.eq_coe_Ico y
  obtain ⟨b,_,hb⟩ := AddCircle.eq_coe_Ico z.2
  let p:MagCoord := ![z.1,b,x,a]
  have he : chart p=(z,(x,y)) := by simp [chart,p,ha,hb]
  have he' : chart (p+e 2)=(z,(x+1,y)) := by simp [chart,p,e,Pi.single_apply,ha,hb]
  have hp : phase m n 2 p=fourier (n:ℤ) y := by simp [phase,p,ha]
  rw [←he',←he,descend_chart f h1 h3,descend_chart f h1 h3,hs,hp]

end
end XuGap.MagneticSliceDerivatives947
#print axioms XuGap.MagneticSliceDerivatives947.desc_first_x_deriv
#print axioms XuGap.MagneticSliceDerivatives947.desc_first_y_deriv
#print axioms XuGap.MagneticSliceDerivatives947.desc_second_x_deriv
#print axioms XuGap.MagneticSliceDerivatives947.desc_second_y_deriv
#print axioms XuGap.MagneticSliceDerivatives947.desc_first_x_seam
#print axioms XuGap.MagneticSliceDerivatives947.desc_second_x_seam
