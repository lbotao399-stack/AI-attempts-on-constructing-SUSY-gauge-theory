import FreeAngleOutput

/-!
# A two-sided inverse between projected ranges with the same operator bound
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open Matrix
open scoped Matrix.L2OpNorm
variable {I : Type} [Fintype I] [DecidableEq I] {B : ℝ}

theorem vector_op (Q : Matrix I I ℂ) (hb : 0 ≤ B)
    (h : ∀ v, vectorNorm (Q *ᵥ v) ≤ B * vectorNorm v) : ‖Q‖ ≤ B := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro v
  change ‖Q.toEuclideanLin v‖ ≤ _
  rw [toEuclideanLin_apply]
  exact h v

theorem vector_op_le (Q : Matrix I I ℂ) (v : I → ℂ) :
    vectorNorm (Q *ᵥ v) ≤ ‖Q‖ * vectorNorm v := by
  rw [l2_opNorm_def]
  let u : EuclideanSpace ℂ I := (WithLp.equiv 2 (I → ℂ)).symm v
  have h := (Q.toEuclideanLin.toContinuousLinearMap).le_opNorm u
  exact h

theorem inverse_on_range (F U P : Matrix I I ℂ) (hp : P*P=P) (hu : U*U=U)
    (hf : U*F=F) (hn : ‖U‖ ≤ 1) (hb : 0 ≤ B)
    (onto : ∀ y, U *ᵥ y = y → ∃ x, P *ᵥ x=x ∧ F *ᵥ x=y)
    (bound : ∀ x, P *ᵥ x=x → vectorNorm x ≤ B * vectorNorm (F *ᵥ x)) :
    ∃ Q, (F*P)*Q=U ∧ Q*(F*P)=P ∧ (F*P)*P=F*P ∧ P*Q=Q ∧ ‖Q‖ ≤ B := by
  have col (i : I) : U *ᵥ (fun j => U j i) = fun j => U j i :=
    funext fun j => congrArg (fun X : Matrix I I ℂ => X j i) hu
  choose q hq hF using fun i => onto _ (col i)
  let Q : Matrix I I ℂ := Matrix.of (fun i j => q j i)
  have h1 : P*Q=Q := by ext i j; exact congrFun (hq j) i
  have h2 : F*Q=U := by ext i j; exact congrFun (hF j) i
  have h3 : Q*(F*P)=P := by
    apply ext_of_mulVec_single
    intro i
    apply sub_eq_zero.mp
    apply vector_zero
    refine (bound _ ?_).trans ?_
    · rw [mulVec_sub,mulVec_mulVec,mulVec_mulVec,←Matrix.mul_assoc,h1,hp]
    · rw [mulVec_sub,mulVec_mulVec,←Matrix.mul_assoc,h2,←Matrix.mul_assoc,hf,
        mulVec_mulVec,sub_self,show vectorNorm (0 : I → ℂ) = 0 from
          norm_zero,mul_zero]
  refine ⟨Q,by rw [Matrix.mul_assoc,h1,h2],h3,by rw [Matrix.mul_assoc,hp],h1,?_⟩
  apply vector_op Q hb
  intro v
  refine (bound _ (by rw [mulVec_mulVec,h1])).trans (mul_le_mul_of_nonneg_left ?_ hb)
  rw [mulVec_mulVec,h2]
  exact (vector_op_le U v).trans (mul_le_of_le_one_left (vector_nonneg _) hn)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.vector_op
#print axioms XuGap.MagneticGrid.SignedCell.vector_op_le
#print axioms XuGap.MagneticGrid.SignedCell.inverse_on_range

/-!
# Existence, exact projections and inverse bound in momentum coordinates
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open Matrix
open scoped Matrix.L2OpNorm
variable (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)

theorem joint_idem : jointBand l k p * jointBand l k p = jointBand l k p := by
  apply ext_of_mulVec_single
  intro i
  obtain ⟨u,w,he⟩ := jointVec_onto (Pi.single i 1)
  rw [←he,←mulVec_mulVec,joint_action,joint_action]
  simp only [filled_idem,vacant_idem]

include hp in
theorem joint_onto (y : Ambient (oddSide l) × Fin 4 → ℂ) (hy : jointMask l *ᵥ y=y) :
    ∃ x, jointBand l k p *ᵥ x=x ∧ jointRow l p *ᵥ x=y := by
  obtain ⟨f,g,rfl⟩ := jointVec_onto y
  rw [mask_action,jointVec_inj] at hy
  obtain ⟨u,w,h,hw,hf,hg⟩ := solve_modes l k p hp f g (congrFun hy.1) hy.2
  refine ⟨jointVec u w,?_,?_⟩
  · rw [joint_action,jointVec_inj]
    exact ⟨funext h,hw⟩
  · rw [joint_output,hf,hg]

include hp in
theorem joint_bound (x : Ambient (oddSide l) × Fin 4 → ℂ) (hx : jointBand l k p *ᵥ x=x) :
    vectorNorm x ≤ inverseConstant * oddSide l * vectorNorm (jointRow l p *ᵥ x) := by
  obtain ⟨u,w,rfl⟩ := jointVec_onto x
  rw [joint_action,jointVec_inj] at hx
  rw [joint_output]
  have hy := joint_lower (pushPlus l p u w) (pushMinus l p u w)
  exact (joint_upper u w).trans (mode_inverse_bound l k p hp u w (congrFun hx.1) hx.2 hy.1 hy.2)

include hp in
theorem joint_inverse :
    ∃ Q, (jointRow l p * jointBand l k p)*Q=jointMask l ∧
      Q*(jointRow l p * jointBand l k p)=jointBand l k p ∧
      (jointRow l p * jointBand l k p)*jointBand l k p=jointRow l p * jointBand l k p ∧
      jointBand l k p * Q=Q ∧ ‖Q‖ ≤ inverseConstant * oddSide l := by
  apply inverse_on_range _ _ _ (joint_idem l k p) (keep_idem _) _ (keep_norm _)
    (mul_nonneg inverseConstant_nonneg (by positivity)) (joint_onto l k p hp) (joint_bound l k p hp)
  rw [jointRow,jointMask,←Matrix.mul_assoc,keep_idem]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.joint_idem
#print axioms XuGap.MagneticGrid.SignedCell.joint_onto
#print axioms XuGap.MagneticGrid.SignedCell.joint_bound
#print axioms XuGap.MagneticGrid.SignedCell.joint_inverse

/-!
# Unitary transport of the two projections, transfer and inverse
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open Matrix
open scoped Matrix.L2OpNorm
variable {I : Type} [Fintype I] [DecidableEq I] {B : ℝ}

theorem intertwine {R A D : Matrix I I ℂ} (hr : R*Rᴴ=1) (h : A*R=R*D) :
    A=R*D*Rᴴ := by rw [←h,Matrix.mul_assoc,hr,Matrix.mul_one]

theorem unitary_bound (R : Matrix I I ℂ) (hr : Rᴴ*R=1) : ‖R‖ ≤ 1 := by
  have ht := l2_opNorm_conjTranspose_mul_self R
  rw [hr] at ht
  nlinarith [unit_bound I]

theorem rotate_inverse (R F U P G T H Q : Matrix I I ℂ) (hr : Rᴴ*R=1) (hs : R*Rᴴ=1)
    (hf : F*R=R*G) (hu : U*R=R*T) (hp : P*R=R*H) (ht : Tᴴ=T) (hh : Hᴴ=H)
    (h1 : G*Q=T) (h2 : Q*G=H) (h3 : G*H=G) (h4 : H*Q=Q) (hb : ‖Q‖ ≤ B) :
    Uᴴ=U ∧ Pᴴ=P ∧ ∃ X, F*X=U ∧ X*F=P ∧ F*P=F ∧ P*X=X ∧ ‖X‖ ≤ B := by
  rw [intertwine hs hf,intertwine hs hu,intertwine hs hp]
  have prod (X Y : Matrix I I ℂ) : (R*X*Rᴴ)*(R*Y*Rᴴ)=R*(X*Y)*Rᴴ := by
    calc
      _ = R*X*(Rᴴ*R)*Y*Rᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hr,Matrix.mul_one,Matrix.mul_assoc R X Y]
  refine ⟨?_,?_,R*Q*Rᴴ,by rw [prod,h1],by rw [prod,h2],by rw [prod,h3],by rw [prod,h4],?_⟩
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ht,Matrix.mul_assoc]
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hh,Matrix.mul_assoc]
  · have hR := unitary_bound _ hr
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_right (norm_nonneg _) hR).trans
      ((l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hR).trans hb))

open XuGap.ActualNativeTorusLift (Torus)

theorem torus_representative (x : Torus) :
    ∃ p : Momentum, (∀ i, |p i| ≤ Real.pi) ∧ torusPoint p=x := by
  let y := fun i => AddCircle.equivIco (1:ℝ) (-1/2) (x i)
  refine ⟨fun i => (y i).1 * (2*Real.pi),fun i => ?_,?_⟩
  · have h := (y i).2
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h.1 Real.pi_pos.le,
      mul_le_mul_of_nonneg_right h.2.le Real.pi_pos.le]
  · funext i
    change (((y i).1 * (2*Real.pi) / (2*Real.pi):ℝ) : UnitAddCircle) = x i
    rw [mul_div_cancel_right₀ _ (by positivity)]
    exact (AddCircle.equivIco (1:ℝ) (-1/2)).symm_apply_apply (x i)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.intertwine
#print axioms XuGap.MagneticGrid.SignedCell.unitary_bound
#print axioms XuGap.MagneticGrid.SignedCell.rotate_inverse
#print axioms XuGap.MagneticGrid.SignedCell.torus_representative

/-!
# All matching native smooth pairs have a uniform free angle
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open Matrix
open scoped Matrix.L2OpNorm

theorem smooth_frame (l k : ℕ) :
    CornerFrame (freeTransfer (smoothRow (oddSide l))*pairBand (oddSide l) k (joinHalf l k))
      (mask (retained (oddSide l))) (pairBand (oddSide l) k (joinHalf l k))
      (inverseConstant * oddSide l) := by
  intro x
  obtain ⟨p,hp,rfl⟩ := torus_representative x
  rw [atPoint_mul,point_mask]
  have hF := joint_transfer l p hp
  have hP := joint_projection l k p hp
  have he :
      atPoint (freeTransfer (smoothRow (oddSide l))) (torusPoint p) *
      atPoint (pairBand (oddSide l) k (joinHalf l k)) (torusPoint p) * jointWaves l p =
      jointWaves l p * (jointRow l p * jointBand l k p) := by
    rw [Matrix.mul_assoc,hP,←Matrix.mul_assoc,hF,Matrix.mul_assoc]
  obtain ⟨Q,h1,h2,h3,h4,hb⟩ := joint_inverse l k p hp
  exact rotate_inverse _ _ _ _ _ _ _ Q (joint_left l p) (joint_right l p)
    he (joint_mask_commute l p) hP (keep_self _) (joint_self l k p) h1 h2 h3 h4 hb

theorem smooth_grams (l k : ℕ) :
    let P := pairBand (oddSide l) k (joinHalf l k)
    let W := freeTransfer (smoothRow (oddSide l))*P
    let B := (inverseConstant^2+1)*(oddSide l:ℝ)^2
    Regular (W*Wᴴ+1-mask (retained (oddSide l))) B ∧ Regular (Wᴴ*W+1-P) B :=
  (smooth_frame l k).grams

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.smooth_frame
#print axioms XuGap.MagneticGrid.SignedCell.smooth_grams

/-!
# The original signed pair at matching scales, without a free spectral hypothesis
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948

theorem smooth_threshold :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧
      ∀ (l k m : ℕ) [NeZero m] (V : Links m (oddSide l)) (A : Config m)
        (C : Matrix (Node m (Digit (oddSide l))) (Node m (Digit (oddSide l))) ℂ)
        (z : ℂ) (δ : ℝ), 0 ≤ δ → δ*(oddSide l:ℝ)^56 ≤ ε → ‖z-1‖ ≤ δ →
        loops V.A δ → loops A δ → Compatible V A δ →
        Both (weight m (rate (oddSide l) b) (digits (oddSide l)) (digits (oddSide l))) C δ →
        PairData V A k (joinHalf l k) (z • smoothColumn V) C
          (smoothRow (oddSide l)) (smoothExtension (oddSide l))
          b nativeRate (Real.exp (8*nativeRate)) endCost (2*endCost) inverseConstant δ := by
  obtain ⟨b,ε,hb,hε,h⟩ := cell_threshold native_positive (Real.exp_pos (8*nativeRate)).le
    end_pos.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) end_pos.le) inverseConstant
  refine ⟨b,ε,hb,hε,?_⟩
  intro l k m _ V A C z δ hd hs hz hv hc he hg
  obtain ⟨hu,hl⟩ := h (oddSide l) δ hd hs
  exact smooth_data k (joinHalf l k) hz hu hl hv hc he hg (smooth_frame l k)

theorem smooth_isomorphism :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧
      ∀ (l k m : ℕ) [NeZero m] (V : Links m (oddSide l)) (A : Config m)
        (C : Matrix (Node m (Digit (oddSide l))) (Node m (Digit (oddSide l))) ℂ)
        (z : ℂ) (δ : ℝ), 0 ≤ δ → δ*(oddSide l:ℝ)^56 ≤ ε → ‖z-1‖ ≤ δ →
        loops V.A δ → loops A δ → Compatible V A δ →
        Both (weight m (rate (oddSide l) b) (digits (oddSide l)) (digits (oddSide l))) C δ →
        let P := pairProjection V A k (joinHalf l k)
        let U := chiral m (oddSide l)
        let W := transfer (z • smoothColumn V) C * P
        let Z := W*Wᴴ+1-U
        let Y := Wᴴ*W+1-P
        let Q := compressed W U
        let B := (inverseConstant^2+1)*(oddSide l:ℝ)^2
        Excludes Z B ∧ Excludes Y B ∧ W*Q=U ∧ Q*W=P ∧ ‖Q‖^2 < 2*B ∧ 0 < Z.det := by
  obtain ⟨b,ε,hb,hε,h⟩ := smooth_threshold
  refine ⟨b,ε,hb,hε,?_⟩
  intro l k m _ V A C z δ hd hs hz hv hc he hg
  exact (h l k m V A C z δ hd hs hz hv hc he hg).isomorphism

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.smooth_threshold
#print axioms XuGap.MagneticGrid.SignedCell.smooth_isomorphism
