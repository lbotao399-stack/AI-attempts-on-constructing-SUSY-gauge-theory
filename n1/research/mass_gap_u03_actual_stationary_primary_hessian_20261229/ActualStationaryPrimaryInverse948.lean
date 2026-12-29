import XuGap.ActualStationaryPrimaryHessian948

/-! Same primary actual finite curl + predictor Hessian, same true
real slice. The fixed exponential inverse rate and row budget depend
only on primitive metric/path/Poincare constants, not torus size.
No arbitrary replacement Hessian. -/
noncomputable section
namespace XuGap.ActualStationaryPrimaryInverse948
open scoped Matrix InnerProductSpace BigOperators
open Matrix
open XuGap.ActualStationaryPrimaryHessian948 XuGap.ActualStationaryRealSliceGap948
open XuGap.ActualStationaryHessianRows948 XuGap.ActualStationarySliceGeometry948
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight XuGap.ActualNativePhysicalSignSize
open XuGap.NativeStationaryInverseRow947
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L]

def cx {X Y : Type*} (A : Matrix X Y ℝ) : Matrix X Y ℂ := A.map Complex.ofRealHom

theorem cx_mul {X Y Z : Type*} [Fintype Y] (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ) :
    cx (A*B)=cx A*cx B := Matrix.map_mul

theorem cx_adjoint {X Y : Type*} (A : Matrix X Y ℝ) : cx Aᴴ=(cx A)ᴴ := by
  ext i j
  simp [cx,Matrix.conjTranspose_apply]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem cx_hessian (D : Matrix J I ℝ) (Q : Matrix L I ℝ) (M : Matrix J J ℝ) (κ : ℝ) :
    complexification (hessian D Q M κ)=(cx D)ᴴ*(cx M)*(cx D)+(κ:ℂ) • ((cx Q)ᴴ*(cx Q)) := by
  change cx (hessian D Q M κ)=_
  unfold hessian
  have e : cx (Dᴴ*M*D+κ • (Qᴴ*Q))=cx (Dᴴ*M*D)+ (κ:ℂ) • cx (Qᴴ*Q) := by
    ext i j
    change (↑((Dᴴ*M*D) i j+κ*(Qᴴ*Q) i j):ℂ) = ↑((Dᴴ*M*D) i j)+(κ:ℂ)*↑((Qᴴ*Q) i j)
    push_cast
    rfl
  rw [e,cx_mul,cx_mul,cx_adjoint,cx_mul,cx_adjoint]

variable {n m : ℕ} [NeZero n]

def td (x y : Site n) : ℝ := torusNatDist n x y

theorem td_tri (x y z : Site n) : td x z≤td x y+td y z := by
  unfold td
  exact_mod_cast torusNatDist_triangle n x y z

theorem td_sym (x y : Site n) : td x y=td y x := by unfold td; rw [torusNatDist_symm]

def rate (a γ K : ℝ) := min a (γ/(2*(K+1)))

theorem rate_pos {a γ K : ℝ} (ha : 0<a) (hγ : 0<γ) (hK : 0≤K) : 0<rate a γ K :=
  lt_min ha (div_pos hγ (by positivity))

theorem rate_budget {a γ K : ℝ} (hγ : 0<γ) (hK : 0≤K) : rate a γ K*K≤γ/2 := by
  have h := mul_le_mul_of_nonneg_right (min_le_right a (γ/(2*(K+1)))) hK
  refine h.trans ?_
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0<2*(K+1))).mpr
  nlinarith only [hγ]

/-- One common fixed exponential row envelope for the actual complex
inverse of the same true real slice Hessian. Primitive inputs have
stronger path rate 2*a and actual Poincare/metric inequalities. -/
theorem primary_inverse (coord : I→Site n×Fin m) (hc : Function.Injective coord)
    (y : J→Site n) (z : L→Site n) (D : Matrix J I ℝ) (Q : Matrix L I ℝ) (M : Matrix J J ℝ)
    (κ μ CL a Cd Cm Cq : ℝ) (hκ : 0<κ) (hμ : 0<μ) (hCL : 0<CL) (ha : 0<a)
    (hd : 0≤Cd) (hm : 0≤Cm) (hq : 0≤Cq)
    (hP : ∀ v : EuclideanSpace ℝ I, ‖v‖^2≤ CL*(‖Matrix.toEuclideanLin D v‖^2+‖Matrix.toEuclideanLin Q v‖^2))
    (hM : ∀ w : EuclideanSpace ℝ J, μ*‖w‖^2≤⟪w,Matrix.toEuclideanLin M w⟫_ℝ)
    (hDr : row (expWeight td (2*a) y (fun i=>(coord i).1)) (cx D) Cd)
    (hDc : col (expWeight td (2*a) y (fun i=>(coord i).1)) (cx D) Cd)
    (hMr : row (expWeight td (2*a) y y) (cx M) Cm) (hMc : col (expWeight td (2*a) y y) (cx M) Cm)
    (hQr : row (expWeight td (2*a) z (fun i=>(coord i).1)) (cx Q) Cq)
    (hQc : col (expWeight td (2*a) z (fun i=>(coord i).1)) (cx Q) Cq)
    (B : Matrix I I ℂ) (hB : complexification (hessian D Q M κ)*B=1) :
    let γ := min μ κ/CL
    let K := (Cd*Cm*Cd+κ*(Cq*Cq))/a
    let c := rate a γ K
    0<c ∧ ∀ o : I,
      (∑ i,Real.exp ((c/2)*sliceDistance coord o i)*‖B o i‖)≤(2/γ)*(m:ℝ)*(∑' u:Index,inverseEnvelope (c/8) u) ∧
      (∑ i,Real.exp ((c/2)*sliceDistance coord i o)*‖B i o‖)≤(2/γ)*(m:ℝ)*(∑' u:Index,inverseEnvelope (c/8) u) := by
  intro γ K c
  have ⟨hγ,hGap⟩ := hessian_complex_gap D Q M κ μ CL hμ hκ hCL hP hM
  have hK : 0≤K := by dsimp [K]; positivity
  have hc0 : 0<c := rate_pos ha hγ hK
  have hca : c≤a := min_le_left _ _
  have hcM : c*K≤γ/2 := rate_budget hγ hK
  have ⟨wr,wc⟩ := hessian_budget td (2*a) κ (by positivity) hκ.le td_tri td_sym
      (fun i=>(coord i).1) y z (cx D) (cx Q) (cx M) _ (cx_hessian D Q M κ)
      Cd Cm Cq hd hm hq hDr hDc hMr hMc hQr hQc
  have ⟨mr,mc⟩ := moment_budget td a ha (fun _ _=>by unfold td; positivity) _ _ _ wr wc
  refine ⟨hc0,fun o=>?_⟩
  have e := slice_inverse_bound coord hc a K γ c (c/2) _ B hB hγ hc0 hca hK hcM
      (by linarith) mr mc hGap o
  simpa only [show (c-c/2)/4=c/8 by ring] using e

/-- Same finite actual operator inverse exists from its primary
positive coercive gap; no arbitrary selected inverse is needed. -/
theorem inverse_exists (A : Matrix I I ℂ) (γ : ℝ) (hγ : 0<γ)
    (h : ∀ v:EuclideanSpace ℂ I,γ*‖v‖≤‖Matrix.toEuclideanLin A v‖) :
    A*A⁻¹=1 ∧ A⁻¹*A=1 := by
  have p : Function.Injective A.mulVec := by
    intro u v huv
    let U : EuclideanSpace ℂ I := (WithLp.equiv 2 (I→ℂ)).symm u
    let V : EuclideanSpace ℂ I := (WithLp.equiv 2 (I→ℂ)).symm v
    have h0 : Matrix.toEuclideanLin A (U-V)=0 := by
      rw [map_sub]
      ext i
      change ((A.mulVec u) i-(A.mulVec v) i)=0
      rw [huv,sub_self]
    have b := h (U-V)
    rw [h0,norm_zero] at b
    have e : ‖U-V‖≤0 := by nlinarith only [b,hγ,norm_nonneg (U-V)]
    have t : U=V := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))
    exact (WithLp.equiv 2 (I→ℂ)).symm.injective t
  have hu := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp p)
  exact ⟨Matrix.mul_nonsing_inv A hu, Matrix.nonsing_inv_mul A hu⟩

/-- The literal matrix inverse of the actual Hessian, existence supplied
from the same primary coercivity, rather than an independent inverse. -/
theorem primary_literal_inverse (coord : I→Site n×Fin m) (hc : Function.Injective coord)
    (y : J→Site n) (z : L→Site n) (D : Matrix J I ℝ) (Q : Matrix L I ℝ) (M : Matrix J J ℝ)
    (κ μ CL a Cd Cm Cq : ℝ) (hκ : 0<κ) (hμ : 0<μ) (hCL : 0<CL) (ha : 0<a)
    (hd : 0≤Cd) (hm : 0≤Cm) (hq : 0≤Cq)
    (hP : ∀ v : EuclideanSpace ℝ I, ‖v‖^2≤ CL*(‖Matrix.toEuclideanLin D v‖^2+‖Matrix.toEuclideanLin Q v‖^2))
    (hM : ∀ w : EuclideanSpace ℝ J, μ*‖w‖^2≤⟪w,Matrix.toEuclideanLin M w⟫_ℝ)
    (hDr : row (expWeight td (2*a) y (fun i=>(coord i).1)) (cx D) Cd)
    (hDc : col (expWeight td (2*a) y (fun i=>(coord i).1)) (cx D) Cd)
    (hMr : row (expWeight td (2*a) y y) (cx M) Cm) (hMc : col (expWeight td (2*a) y y) (cx M) Cm)
    (hQr : row (expWeight td (2*a) z (fun i=>(coord i).1)) (cx Q) Cq)
    (hQc : col (expWeight td (2*a) z (fun i=>(coord i).1)) (cx Q) Cq)
    :
    let B := (complexification (hessian D Q M κ))⁻¹
    let γ := min μ κ/CL
    let K := (Cd*Cm*Cd+κ*(Cq*Cq))/a
    let c := rate a γ K
    0<c ∧ ∀ o : I,
      (∑ i,Real.exp ((c/2)*sliceDistance coord o i)*‖B o i‖)≤(2/γ)*(m:ℝ)*(∑' u:Index,inverseEnvelope (c/8) u) ∧
      (∑ i,Real.exp ((c/2)*sliceDistance coord i o)*‖B i o‖)≤(2/γ)*(m:ℝ)*(∑' u:Index,inverseEnvelope (c/8) u) := by
  intro B γ K c
  obtain ⟨hγ,hGap⟩ := hessian_complex_gap D Q M κ μ CL hμ hκ hCL hP hM
  have hB : complexification (hessian D Q M κ)*B=1 := (inverse_exists _ _ hγ hGap).1
  exact primary_inverse coord hc y z D Q M κ μ CL a Cd Cm Cq hκ hμ hCL ha hd hm hq
    hP hM hDr hDc hMr hMc hQr hQc B hB

end XuGap.ActualStationaryPrimaryInverse948
end

#print axioms XuGap.ActualStationaryPrimaryInverse948.cx_hessian
#print axioms XuGap.ActualStationaryPrimaryInverse948.primary_inverse

#print axioms XuGap.ActualStationaryPrimaryInverse948.inverse_exists

#print axioms XuGap.ActualStationaryPrimaryInverse948.primary_literal_inverse
