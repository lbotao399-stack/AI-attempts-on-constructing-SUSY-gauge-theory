import XuGap.MagneticLandauFourierSynthesis947
namespace XuGap.MagneticTheta947
open XuGap.MagneticLandauFourierSynthesis947
noncomputable section

def theta (m : ℕ) (A : ℤ→ℂ) (x y : ℝ) : ℂ :=
  ∑' k : ℤ, gaussianCoeff m A k x * fourier k (y : UnitAddCircle)

/-- The actual reconstructed magnetic section satisfies its transition law. -/
theorem theta_seam (m : ℕ) (hm : 0 < m) (A : ℤ→ℂ)
    (hA : ∀ k, A (k-(m:ℤ))=A k) (x y : ℝ) :
    theta m A (x+1) y = fourier (m:ℤ) (y:UnitAddCircle)*theta m A x y := by
  unfold theta
  rw [←tsum_mul_left]
  let e : ℤ ≃ ℤ := Equiv.addRight (m:ℤ)
  rw [←e.tsum_eq (fun k : ℤ => gaussianCoeff m A k (x+1)*fourier k (y:UnitAddCircle))]
  apply tsum_congr
  intro k
  change gaussianCoeff m A (k+(m:ℤ)) (x+1)*fourier (k+(m:ℤ)) (y:UnitAddCircle) = _
  have hp : A (k+(m:ℤ))=A k := by
    have hh := hA (k+(m:ℤ))
    simpa using hh.symm
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hx : x+1-((k+(m:ℤ):ℤ):ℝ)/(m:ℝ)=x-(k:ℝ)/(m:ℝ) := by
    push_cast
    field_simp
    ring
  rw [fourier_add,gaussianCoeff,gaussianCoeff,hx,hp]
  ring

theorem theta_term_norm (m : ℕ) (A : ℤ→ℂ) (x y : ℝ) (k:ℤ) :
    ‖gaussianCoeff m A k x * fourier k (y:UnitAddCircle)‖ =
      ‖gaussianCoeff m A k x‖ := by
  rw [norm_mul]
  have h : ‖fourier k (y:UnitAddCircle)‖=1 := Circle.norm_coe _
  rw [h,mul_one]

theorem theta_summable (m : ℕ) (hm:0 < m) (A : ℤ→ℂ) (C x y:ℝ)
    (hA : ∀ k, ‖A k‖ ≤ C) :
    Summable (fun k:ℤ => gaussianCoeff m A k x * fourier k (y:UnitAddCircle)) := by
  apply Summable.of_norm
  simpa only [theta_term_norm,pow_zero,one_mul] using
    gaussianCoeff_poly_summable m hm A C x hA 0

/-- The exact y derivative of the normally convergent theta section. -/
theorem theta_y_deriv (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C x y:ℝ)
    (hA:∀ k, ‖A k‖ ≤ C) :
    HasDerivAt (theta m A x)
      (∑' k:ℤ, gaussianCoeff m A k x *
        (2*↑Real.pi*Complex.I*(k:ℂ)*fourier k (y:UnitAddCircle))) y := by
  unfold theta
  have hs := (gaussianCoeff_poly_summable m hm A C x hA 1).mul_left (2*Real.pi)
  simp only [pow_one] at hs
  apply hasDerivAt_tsum (g := fun (k:ℤ) (z:ℝ) => gaussianCoeff m A k x * fourier k (z:UnitAddCircle)) (g' := fun (k:ℤ) (z:ℝ) => gaussianCoeff m A k x * (2*↑Real.pi*Complex.I*(k:ℂ)*fourier k (z:UnitAddCircle))) hs
  · intro k z
    simpa only [Complex.ofReal_one,div_one] using
      (hasDerivAt_fourier (1:ℝ) k z).const_mul (gaussianCoeff m A k x)
  · intro k z
    have h : ‖fourier k (z:UnitAddCircle)‖=1 := Circle.norm_coe _
    rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,h,Complex.norm_I,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_intCast]
    norm_num
    rw [Int.cast_natAbs,Int.cast_abs]
    ring_nf
    exact le_rfl
  · exact theta_summable m hm A C x 0 hA


theorem gaussianCoeff_deriv (m : ℕ) (hm : 0 < m) (A:ℤ→ℂ) (k:ℤ) (x:ℝ) :
    HasDerivAt (gaussianCoeff m A k)
      ((-(2*Real.pi*((m:ℝ)*x-(k:ℝ)))) • gaussianCoeff m A k x) x := by
  have d := (hasDerivAt_id x).sub_const ((k:ℝ)/(m:ℝ))
  have de := ((d.pow 2).const_mul (-(Real.pi*(m:ℝ)))).exp
  have h := de.smul_const (A k)
  unfold gaussianCoeff
  convert h using 1
  rw [smul_smul]
  congr 1
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

theorem theta_x_deriv (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C x y:ℝ)
    (hA:∀ k, ‖A k‖ ≤ C) :
    HasDerivAt (fun z => theta m A z y)
      (∑' k:ℤ, ((-(2*Real.pi*((m:ℝ)*x-(k:ℝ)))) • gaussianCoeff m A k x) *
        fourier k (y:UnitAddCircle)) x := by
  let R := |x|+1
  let B := Real.exp (Real.pi*(m:ℝ)*R^2)*C
  let d := Real.pi/(2*(m:ℝ))
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : 0 < d := by dsimp [d]; positivity
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hA 0)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : Summable (fun k:ℤ => 2*Real.pi*((m:ℝ)*R+(k.natAbs:ℝ)) *
      (B*Real.exp (-d*(k.natAbs:ℝ)))) := by
    have h0 := (int_poly_exp_summable 0 d hd).mul_left ((2*Real.pi)*(m:ℝ)*R*B)
    have h1 := (int_poly_exp_summable 1 d hd).mul_left ((2*Real.pi)*B)
    apply (h0.add h1).congr
    intro k
    simp only [pow_zero,one_mul,pow_one]
    ring
  unfold theta
  apply hasDerivAt_tsum_of_isPreconnected
    (g := fun (k:ℤ) (z:ℝ) => gaussianCoeff m A k z * fourier k (y:UnitAddCircle))
    (g' := fun (k:ℤ) (z:ℝ) => ((-(2*Real.pi*((m:ℝ)*z-(k:ℝ)))) • gaussianCoeff m A k z) * fourier k (y:UnitAddCircle))
    hs (t:=Set.Ioo (x-1) (x+1)) (y₀:=x) isOpen_Ioo isPreconnected_Ioo
  · intro k z hz
    exact (gaussianCoeff_deriv m hm A k z).mul_const _
  · intro k z hz
    have hz' : |z| ≤ R := by
      have hx := le_abs_self x
      have hn := neg_abs_le x
      dsimp [R]
      rw [abs_le]
      constructor <;> linarith [hz.1,hz.2]
    have hk : |(k:ℝ)|=(k.natAbs:ℝ) := by rw [Int.cast_natAbs,Int.cast_abs]
    have ha : |(m:ℝ)*z-(k:ℝ)| ≤ (m:ℝ)*R+k.natAbs := by
      calc
        _ ≤ |(m:ℝ)*z|+|(k:ℝ)| := abs_sub _ _
        _ ≤ _ := by rw [abs_mul,abs_of_pos hm',hk]; gcongr
    have hf : ‖fourier k (y:UnitAddCircle)‖=1 := Circle.norm_coe _
    rw [norm_mul,norm_smul,hf,mul_one,Real.norm_eq_abs,abs_neg,abs_mul,
      abs_of_pos (by positivity : 0<2*Real.pi)]
    calc
      _ = (2*Real.pi)*(|(m:ℝ)*z-(k:ℝ)| * ‖gaussianCoeff m A k z‖) := by ring
      _ ≤ (2*Real.pi)*(((m:ℝ)*R+k.natAbs)*(B*Real.exp (-d*(k.natAbs:ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul ha (gaussianCoeff_uniform_tail m hm A C R z k hA hz')
            (norm_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring
  · exact ⟨by linarith,by linarith⟩
  · exact theta_summable m hm A C x y hA
  · exact ⟨by linarith,by linarith⟩



/-- Exact Landau equation for the reconstructed section: the two real
partial derivatives and the connection term cancel, with the magnetic seam
given by theta_seam. -/
theorem theta_landau (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C x y:ℝ)
    (hA:∀ k, ‖A k‖ ≤ C) :
    deriv (fun z => theta m A z y) x + Complex.I * deriv (theta m A x) y +
      (2*↑Real.pi*(m:ℂ)*(x:ℂ))*theta m A x y = 0 := by
  rw [(theta_x_deriv m hm A C x y hA).deriv,(theta_y_deriv m hm A C x y hA).deriv]
  let f : ℤ→ℂ := fun k => gaussianCoeff m A k x * fourier k (y:UnitAddCircle)
  let b : ℤ→ℂ := fun k => (2*↑Real.pi*(k:ℂ))*f k
  let c : ℂ := 2*↑Real.pi*(m:ℂ)*(x:ℂ)
  have hf : Summable f := theta_summable m hm A C x y hA
  have hb : Summable b := by
    apply Summable.of_norm
    have hs := (gaussianCoeff_poly_summable m hm A C x hA 1).mul_left (2*Real.pi)
    apply hs.congr
    intro k
    change _ = ‖(2*↑Real.pi*(k:ℂ)) * (gaussianCoeff m A k x * fourier k (y:UnitAddCircle))‖
    rw [norm_mul,norm_mul,norm_mul,theta_term_norm,Complex.norm_intCast,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Int.cast_natAbs,Int.cast_abs]
    norm_num
    ring
  have hx : (fun k : ℤ => ((-(2*Real.pi*((m:ℝ)*x-(k:ℝ)))) • gaussianCoeff m A k x) *
      fourier k (y:UnitAddCircle)) = fun k => b k-c*f k := by
    funext k
    dsimp [b,c,f]
    push_cast
    ring
  have hy : (fun k : ℤ => gaussianCoeff m A k x *
        (2*↑Real.pi*Complex.I*(k:ℂ)*fourier k (y:UnitAddCircle))) = fun k => Complex.I*b k := by
    funext k
    dsimp [b,f]
    ring
  rw [hx,hy,hb.tsum_sub (hf.mul_left c),tsum_mul_left,tsum_mul_left]
  change ((∑' k, b k)-c*(∑' k, f k))+ Complex.I*(Complex.I*(∑' k,b k))+c*(∑' k,f k)=0
  rw [←mul_assoc,Complex.I_mul_I]
  ring

end
end XuGap.MagneticTheta947
#print axioms XuGap.MagneticTheta947.theta_seam
#print axioms XuGap.MagneticTheta947.theta_term_norm
#print axioms XuGap.MagneticTheta947.theta_summable
#print axioms XuGap.MagneticTheta947.theta_y_deriv

#print axioms XuGap.MagneticTheta947.gaussianCoeff_deriv
#print axioms XuGap.MagneticTheta947.theta_x_deriv

#print axioms XuGap.MagneticTheta947.theta_landau
