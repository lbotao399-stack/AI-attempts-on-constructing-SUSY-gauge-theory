import XuGap.MagneticGroundCover947
import XuGap.MagneticSpinComponentEnergy947
namespace XuGap.MagneticGroundNull947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticCoverDescent947 XuGap.MagneticPhysicalSeam947 XuGap.MagneticCoverCov947
open XuGap.MagneticGroundFrame947 XuGap.MagneticGroundDerivatives947 XuGap.MagneticGroundProjection947
open XuGap.MagneticProductFrame947 XuGap.MagneticGroundCover947
open XuGap.MagneticPhysicalScalarSlices947 XuGap.MagneticJointPlaneFloor947 XuGap.MagneticSpinComponentEnergy947
open XuGap.MagneticTwoPlaneGap947 XuGap.MagneticCovariantFourier947

abbrev Rect := ℝ×UnitAddCircle

def normFactor (m:ℕ) : ℂ := (((Real.sqrt (groundNormSq m))⁻¹:ℝ):ℂ)

def φX (m:ℕ) (r:Fin m) (z:Rect) : ℂ := normFactor m*groundX m r z.1 z.2

def φY (m:ℕ) (r:Fin m) (z:Rect) : ℂ := normFactor m*groundY m r z.1 z.2

theorem φ_val (m:ℕ) (hm:0 < m) (r:Fin m) (z:Rect) :
    φ m hm r z=normFactor m*ground m r z.1 z.2 := rfl

theorem φ_x_deriv (m:ℕ) (hm:0 < m) (r:Fin m) (x:ℝ) (y:UnitAddCircle) :
    HasDerivAt (fun t:ℝ=>φ m hm r (t,y)) (φX m r (x,y)) x := by
  simp_rw [φ_val]
  exact (groundX_deriv m hm r x y).const_mul _

theorem φ_y_deriv (m:ℕ) (hm:0 < m) (r:Fin m) (x y:ℝ) :
    HasDerivAt (fun t:ℝ=>φ m hm r (x,(t:UnitAddCircle))) (φY m r (x,(y:UnitAddCircle))) y := by
  simp_rw [φ_val]
  exact (groundY_deriv m hm r x y).const_mul _

theorem φ_landau (m:ℕ) (hm:0 < m) (r:Fin m) (x:ℝ) (y:UnitAddCircle) :
    φX m r (x,y)+Complex.I*(φY m r (x,y)-
      (2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(x:ℂ))*φ m hm r (x,y))=0 := by
  have h := ground_landau_equation m r x y
  unfold covY at h
  rw [φ_val]
  unfold φX φY
  linear_combination (normFactor m)*h

theorem ground_scalar (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n)
    (k:Fin 4) (z:HaarRect) :
    scalar (positiveGroundCover m n hm hn p) k z =
      if k=0 then tensorRow m n hm hn p z else 0 := by
  unfold scalar
  rw [positiveGroundCover_descend]
  fin_cases k <;> rfl

/-- All actual first-plane coordinate derivatives of the true ground
cover are exactly the independently constructed theta derivatives;
uniqueness of the original real slice derivative pays this identity. -/
theorem ground_left_data (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n)
    (k:Fin 4) (z:HaarRect) :
    let f:=positiveGroundCover m n hm hn p
    let hf:ContDiff ℝ 1 f := (positiveGroundCover_contDiff_two m n hm hn p).of_le (by norm_num)
    let d:=physicalLeftData m n f k hf (positiveGroundCover_seam m n hm hn p)
    d.ux z=(if k=0 then φX m p.1 z.1*φ n hn p.2 z.2 else 0) ∧
      d.uy z=(if k=0 then φY m p.1 z.1*φ n hn p.2 z.2 else 0) := by
  dsimp only
  let f:=positiveGroundCover m n hm hn p
  let hf:ContDiff ℝ 1 f := (positiveGroundCover_contDiff_two m n hm hn p).of_le (by norm_num)
  let d:=physicalLeftData m n f k hf (positiveGroundCover_seam m n hm hn p)
  have hdu (w:HaarRect):d.u w=if k=0 then tensorRow m n hm hn p w else 0 :=
    ground_scalar m n hm hn p k w
  have hx := d.xDeriv z.1.1 z.1.2 z.2
  obtain ⟨y,_,hy⟩ := AddCircle.eq_coe_Ico z.1.2
  have hy' := d.yDeriv z.1.1 y z.2
  rw [hy] at hy'
  by_cases hk:k=0
  · have hxa := (φ_x_deriv m hm p.1 z.1.1 z.1.2).mul_const (φ n hn p.2 z.2)
    have he : (fun t:ℝ=>d.u ((t,z.1.2),z.2))=fun t=>φ m hm p.1 (t,z.1.2)*φ n hn p.2 z.2 := by
      funext t
      rw [hdu,if_pos hk]
      rfl
    rw [he] at hx
    have hya := (φ_y_deriv m hm p.1 z.1.1 y).mul_const (φ n hn p.2 z.2)
    have he' : (fun t:ℝ=>d.u ((z.1.1,(t:UnitAddCircle)),z.2))=
        fun t:ℝ=>φ m hm p.1 (z.1.1,(t:UnitAddCircle))*φ n hn p.2 z.2 := by
      funext t
      rw [hdu,if_pos hk]
      rfl
    rw [he'] at hy'
    have hya' : HasDerivAt (fun t:ℝ=>φ m hm p.1 (z.1.1,(t:UnitAddCircle))*φ n hn p.2 z.2)
        (φY m p.1 z.1*φ n hn p.2 z.2) y := by simpa only [hy] using hya
    change d.ux z=_ ∧ d.uy z=_
    rw [if_pos hk,if_pos hk]
    exact ⟨hx.unique hxa,hy'.unique hya'⟩
  · have he : (fun t:ℝ=>d.u ((t,z.1.2),z.2))=fun _=>0 := by
      funext t
      rw [hdu,if_neg hk]
    rw [he] at hx
    have he' : (fun t:ℝ=>d.u ((z.1.1,(t:UnitAddCircle)),z.2))=fun _=>0 := by
      funext t
      rw [hdu,if_neg hk]
    rw [he'] at hy'
    change d.ux z=_ ∧ d.uy z=_
    rw [if_neg hk,if_neg hk]
    exact ⟨hx.unique (hasDerivAt_const _ _),hy'.unique (hasDerivAt_const _ _)⟩

/-- Same exact second-plane derivatives with the actual right-plane
spectator order. -/
theorem ground_right_data (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n)
    (k:Fin 4) (z:HaarRect) :
    let f:=positiveGroundCover m n hm hn p
    let hf:ContDiff ℝ 1 f := (positiveGroundCover_contDiff_two m n hm hn p).of_le (by norm_num)
    let d:=physicalRightData m n f k hf (positiveGroundCover_seam m n hm hn p)
    d.ux z.swap=(if k=0 then φ m hm p.1 z.1*φX n p.2 z.2 else 0) ∧
      d.uy z.swap=(if k=0 then φ m hm p.1 z.1*φY n p.2 z.2 else 0) := by
  dsimp only
  let f:=positiveGroundCover m n hm hn p
  let hf:ContDiff ℝ 1 f := (positiveGroundCover_contDiff_two m n hm hn p).of_le (by norm_num)
  let d:=physicalRightData m n f k hf (positiveGroundCover_seam m n hm hn p)
  have hdu (w:HaarRect):d.u w=if k=0 then tensorRow m n hm hn p w.swap else 0 :=
    ground_scalar m n hm hn p k w.swap
  have hx := d.xDeriv z.2.1 z.2.2 z.1
  obtain ⟨y,_,hy⟩ := AddCircle.eq_coe_Ico z.2.2
  have hy' := d.yDeriv z.2.1 y z.1
  rw [hy] at hy'
  by_cases hk:k=0
  · have hxa := (φ_x_deriv n hn p.2 z.2.1 z.2.2).const_mul (φ m hm p.1 z.1)
    have he : (fun t:ℝ=>d.u ((t,z.2.2),z.1))=fun t=>φ m hm p.1 z.1*φ n hn p.2 (t,z.2.2) := by
      funext t
      rw [hdu,if_pos hk]
      rfl
    rw [he] at hx
    have hya := (φ_y_deriv n hn p.2 z.2.1 y).const_mul (φ m hm p.1 z.1)
    have he' : (fun t:ℝ=>d.u ((z.2.1,(t:UnitAddCircle)),z.1))=
        fun t:ℝ=>φ m hm p.1 z.1*φ n hn p.2 (z.2.1,(t:UnitAddCircle)) := by
      funext t
      rw [hdu,if_pos hk]
      rfl
    rw [he'] at hy'
    have hya' : HasDerivAt (fun t:ℝ=>φ m hm p.1 z.1*φ n hn p.2 (z.2.1,(t:UnitAddCircle)))
        (φ m hm p.1 z.1*φY n p.2 z.2) y := by simpa only [hy] using hya
    change d.ux z.swap=_ ∧ d.uy z.swap=_
    rw [if_pos hk,if_pos hk]
    exact ⟨hx.unique hxa,hy'.unique hya'⟩
  · have he : (fun t:ℝ=>d.u ((t,z.2.2),z.1))=fun _=>0 := by
      funext t
      rw [hdu,if_neg hk]
    rw [he] at hx
    have he' : (fun t:ℝ=>d.u ((z.2.1,(t:UnitAddCircle)),z.1))=fun _=>0 := by
      funext t
      rw [hdu,if_neg hk]
    rw [he'] at hy'
    change d.ux z.swap=_ ∧ d.uy z.swap=_
    rw [if_neg hk,if_neg hk]
    exact ⟨hx.unique (hasDerivAt_const _ _),hy'.unique (hasDerivAt_const _ _)⟩

/-- Exact first-plane scalar energy vanishes for the physical ground
cover. Slot0 requires the annihilator sign; all other slots are zero. -/
theorem ground_Lenergy_zero (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n)
    (k:Fin 4) (s:ℝ) (hk:k=0→s=1) (z:HaarRect) :
    let f:=positiveGroundCover m n hm hn p
    let hf:ContDiff ℝ 1 f := (positiveGroundCover_contDiff_two m n hm hn p).of_le (by norm_num)
    Lenergy m n f hf (positiveGroundCover_seam m n hm hn p) k s z=0 := by
  dsimp only
  unfold Lenergy leftEnergy firstOrder covY
  let d := physicalLeftData m n (positiveGroundCover m n hm hn p) k
    ((positiveGroundCover_contDiff_two m n hm hn p).of_le (by norm_num))
    (positiveGroundCover_seam m n hm hn p)
  have hd : d.ux z=(if k=0 then φX m p.1 z.1*φ n hn p.2 z.2 else 0) ∧
      d.uy z=(if k=0 then φY m p.1 z.1*φ n hn p.2 z.2 else 0) :=
    ground_left_data m n hm hn p k z
  change (s:ℂ)*d.ux z+Complex.I*(d.uy z-2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(z.1.1:ℂ)*d.u z)=0
  rw [hd.1,hd.2]
  change (s:ℂ)*(if k=0 then φX m p.1 z.1*φ n hn p.2 z.2 else 0)+
    Complex.I*((if k=0 then φY m p.1 z.1*φ n hn p.2 z.2 else 0)-
       2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(z.1.1:ℂ)*scalar (positiveGroundCover m n hm hn p) k z)=0
  rw [ground_scalar]
  by_cases h:k=0
  · rw [if_pos h,if_pos h,if_pos h,hk h]
    norm_num only [Complex.ofReal_one,one_mul]
    unfold tensorRow
    have hφ := φ_landau m hm p.1 z.1.1 z.1.2
    linear_combination (φ n hn p.2 z.2)*hφ
  · rw [if_neg h,if_neg h,if_neg h]
    simp

theorem ground_Renergy_zero (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n)
    (k:Fin 4) (s:ℝ) (hk:k=0→s=1) (z:HaarRect) :
    let f:=positiveGroundCover m n hm hn p
    let hf:ContDiff ℝ 1 f := (positiveGroundCover_contDiff_two m n hm hn p).of_le (by norm_num)
    Renergy m n f hf (positiveGroundCover_seam m n hm hn p) k s z=0 := by
  dsimp only
  unfold Renergy leftEnergy firstOrder covY
  let d := physicalRightData m n (positiveGroundCover m n hm hn p) k
    ((positiveGroundCover_contDiff_two m n hm hn p).of_le (by norm_num))
    (positiveGroundCover_seam m n hm hn p)
  have hd : d.ux z.swap=(if k=0 then φ m hm p.1 z.1*φX n p.2 z.2 else 0) ∧
      d.uy z.swap=(if k=0 then φ m hm p.1 z.1*φY n p.2 z.2 else 0) :=
    ground_right_data m n hm hn p k z
  change (s:ℂ)*d.ux z.swap+Complex.I*(d.uy z.swap-2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(z.2.1:ℂ)*d.u z.swap)=0
  rw [hd.1,hd.2]
  change (s:ℂ)*(if k=0 then φ m hm p.1 z.1*φX n p.2 z.2 else 0)+
    Complex.I*((if k=0 then φ m hm p.1 z.1*φY n p.2 z.2 else 0)-
       2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(z.2.1:ℂ)*scalar (positiveGroundCover m n hm hn p) k z)=0
  rw [ground_scalar]
  by_cases h:k=0
  · rw [if_pos h,if_pos h,if_pos h,hk h]
    norm_num only [Complex.ofReal_one,one_mul]
    unfold tensorRow
    have hφ := φ_landau n hn p.2 z.2.1 z.2.2
    linear_combination (φ m hm p.1 z.1)*hφ
  · rw [if_neg h,if_neg h,if_neg h]
    simp

/-- Every literal normalized smooth θ×θ cover is a genuine zero mode
of both actual plane Dirac operators. This proves the lower frame,
rather than just an energy-complement estimate. -/
theorem positiveGroundCover_null (m n:ℕ) (hm:0 < m) (hn:0 < n) (p:Fin m×Fin n) (x:MagCoord) :
    D m n 0 1 (positiveGroundCover m n hm hn p) x=0 ∧
      D m n 2 3 (positiveGroundCover m n hm hn p) x=0 := by
  let f := positiveGroundCover m n hm hn p
  have hf : ContDiff ℝ 1 f := (positiveGroundCover_contDiff_two m n hm hn p).of_le (by norm_num)
  have hs := positiveGroundCover_seam m n hm hn p
  have h1 : ∀ x,f (x+e 1)=f x := by intro x; simpa [phase] using hs 1 x
  have h3 : ∀ x,f (x+e 3)=f x := by intro x; simpa [phase] using hs 3 x
  have hd := hf.differentiable (by norm_num)
  have hL (z:HaarRect) : ‖descend (D m n 0 1 f) z‖^2=0 := by
    rw [physical_L_components m n f hf hs,
      ground_Lenergy_zero m n hm hn p 0 1 (fun _=>rfl),
      ground_Lenergy_zero m n hm hn p 1 1 (fun _=>rfl),
      ground_Lenergy_zero m n hm hn p 2 (-1) (fun h=>((by decide : (2:Fin 4)≠0) h).elim),
      ground_Lenergy_zero m n hm hn p 3 (-1) (fun h=>((by decide : (3:Fin 4)≠0) h).elim)]
    norm_num
  have hR (z:HaarRect) : ‖descend (D m n 2 3 f) z‖^2=0 := by
    rw [physical_R_components m n f hf hs,
      ground_Renergy_zero m n hm hn p 0 1 (fun _=>rfl),
      ground_Renergy_zero m n hm hn p 1 (-1) (fun h=>((by decide : (1:Fin 4)≠0) h).elim),
      ground_Renergy_zero m n hm hn p 2 1 (fun _=>rfl),
      ground_Renergy_zero m n hm hn p 3 (-1) (fun h=>((by decide : (3:Fin 4)≠0) h).elim)]
    norm_num
  have ha:=hL (chart x)
  have hb:=hR (chart x)
  rw [descend_chart _ (D_periodic_y m n 0 1 1 (Or.inl rfl) f hd h1)
    (D_periodic_y m n 0 1 3 (Or.inr rfl) f hd h3)] at ha
  rw [descend_chart _ (D_periodic_y m n 2 3 1 (Or.inl rfl) f hd h1)
    (D_periodic_y m n 2 3 3 (Or.inr rfl) f hd h3)] at hb
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp ha),norm_eq_zero.mp (sq_eq_zero_iff.mp hb)⟩

end
end XuGap.MagneticGroundNull947
#print axioms XuGap.MagneticGroundNull947.φ_val
#print axioms XuGap.MagneticGroundNull947.φ_x_deriv
#print axioms XuGap.MagneticGroundNull947.φ_y_deriv
#print axioms XuGap.MagneticGroundNull947.φ_landau
#print axioms XuGap.MagneticGroundNull947.ground_scalar
#print axioms XuGap.MagneticGroundNull947.ground_left_data
#print axioms XuGap.MagneticGroundNull947.ground_right_data

#print axioms XuGap.MagneticGroundNull947.ground_Lenergy_zero
#print axioms XuGap.MagneticGroundNull947.ground_Renergy_zero
#print axioms XuGap.MagneticGroundNull947.positiveGroundCover_null
