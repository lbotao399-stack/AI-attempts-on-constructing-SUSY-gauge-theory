import SignedCellStrip
import SignedCellAdjoint

/-!
# Both free Grams from one inverse on the occupied range
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open scoped Matrix.L2OpNorm
open Matrix
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem unit_bound (I : Type) [Fintype I] [DecidableEq I] :
    ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (1 : Matrix I I ℂ)
  rw [conjTranspose_one,Matrix.one_mul] at h
  nlinarith

theorem inverse_from_right (Z Q : Matrix I I ℂ) (h : Z*Q = 1) :
    IsUnit Z ∧ Ring.inverse Z = Q := by
  have hu := Matrix.isUnit_of_right_inverse h
  exact ⟨hu,by rw [← Ring.inverse_mul_cancel_left Z Q hu,h,Matrix.mul_one]⟩

theorem complement (P : Matrix I I ℂ) (hp : P*P=P) (hh : Pᴴ=P) :
    ‖1-P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (1-P)
  rw [conjTranspose_sub,conjTranspose_one,hh,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero] at h
  nlinarith

omit [DecidableEq J] in
theorem target_frame (W : Matrix I J ℂ) (B : Matrix J I ℂ)
    (hw : W*B=1) (hp : (B*W)ᴴ=B*W) :
    IsUnit (W*Wᴴ) ∧ Ring.inverse (W*Wᴴ) = Bᴴ*B := by
  apply inverse_from_right
  calc
    W*Wᴴ*(Bᴴ*B) = W*(Wᴴ*Bᴴ)*B := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [←conjTranspose_mul,hp,←Matrix.mul_assoc,hw,Matrix.one_mul,hw]

theorem source_frame (W : Matrix I J ℂ) (B : Matrix J I ℂ) (P : Matrix J J ℂ)
    (hw : W*B=1) (hb : B*W=P) (hh : Pᴴ=P) :
    IsUnit (Wᴴ*W+1-P) ∧ Ring.inverse (Wᴴ*W+1-P) = B*Bᴴ+1-P := by
  have he : W*P=W := by rw [←hb,←Matrix.mul_assoc,hw,Matrix.one_mul]
  have hf : P*B=B := by rw [←hb,Matrix.mul_assoc,hw,Matrix.mul_one]
  have hp : P*P=P := by rw [←hb,←Matrix.mul_assoc,hb,hf,hb]
  have hu : Wᴴ*W*(B*Bᴴ)=P := by
    rw [Matrix.mul_assoc,←Matrix.mul_assoc W,hw,Matrix.one_mul,←conjTranspose_mul,hb,hh]
  have hz : Wᴴ*W*(1-P)=0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,he,sub_self]
  have hy : (1-P)*(B*Bᴴ)=0 := by
    rw [←Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,hf,sub_self,Matrix.zero_mul]
  have hx : (1-P)*(1-P)=1-P := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  apply inverse_from_right
  rw [add_sub_assoc,add_sub_assoc,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    hu,hz,hy,hx,zero_add,add_zero,add_sub_cancel]

theorem frame_bounds {B0 L : ℝ} (W : Matrix I J ℂ) (B : Matrix J I ℂ) (P : Matrix J J ℂ)
    (hw : W*B=1) (hb : B*W=P) (hh : Pᴴ=P)
    (hl : 1 ≤ L) (hn : ‖B‖ ≤ B0*L) :
    (IsUnit (W*Wᴴ) ∧ ‖Ring.inverse (W*Wᴴ)‖ ≤ (B0^2+1)*L^2) ∧
    (IsUnit (Wᴴ*W+1-P) ∧ ‖Ring.inverse (Wᴴ*W+1-P)‖ ≤ (B0^2+1)*L^2) := by
  have hp : P*P=P := by
    rw [←hb,Matrix.mul_assoc,← Matrix.mul_assoc W,hw,Matrix.one_mul]
  obtain ⟨hr,er⟩ := target_frame W B hw (by rw [hb,hh])
  obtain ⟨hs,es⟩ := source_frame W B P hw hb hh
  have he : ‖B‖ * ‖B‖ ≤ B0^2*L^2 := by
    rw [←sq,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hn _
  refine ⟨⟨hr,?_⟩,hs,?_⟩
  · rw [er,l2_opNorm_conjTranspose_mul_self]
    nlinarith [sq_nonneg L]
  · rw [es,add_sub_assoc]
    refine (norm_add_le _ _).trans ((add_le_add (l2_opNorm_mul _ _) (complement P hp hh)).trans ?_)
    rw [l2_opNorm_conjTranspose]
    nlinarith [one_le_pow₀ hl (n:=2)]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.unit_bound
#print axioms XuGap.MagneticGrid.SignedCell.inverse_from_right
#print axioms XuGap.MagneticGrid.SignedCell.complement
#print axioms XuGap.MagneticGrid.SignedCell.target_frame
#print axioms XuGap.MagneticGrid.SignedCell.source_frame
#print axioms XuGap.MagneticGrid.SignedCell.frame_bounds

/-!
# A true inverse and the complete rooted constant packet
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open XuGap.ActualStationaryCurvedGramInverse948
open XuGap.ActualStationaryWeightedGramReserve948
open XuGap.ActualStationaryCompleteInverseBudget948
open XuGap.ActualStationaryCompleteFamilyBudget948 (budget)
open XuGap.ActualStationaryInverseRoster948 (constant)

variable [Fintype I] [DecidableEq I] {d : I → I → ℝ} {Z Q Y : Matrix I I ℂ} {A B D q : ℝ}

structure Corrected (d : I → I → ℝ) (a : ℝ) (Z Q : Matrix I I ℂ) (B q : ℝ) : Prop where
  unit : IsUnit Z
  formula : Ring.inverse Z = curvedInverse Z Q
  residual : Both (pure d a) (1-Z*Q) q
  inverse : Both (pure d a) (Ring.inverse Z) (2*B)
  change : Both (pure d a) (Ring.inverse Z-Q) (2*B*q)

theorem Corrected.rooted (h : Corrected d a Z Q B q) (hd : ∀ i j, 0 ≤ d i j)
    (hb : b < a) {M : Type} (ρ : I → M → ℝ) :
    budget (constant (M:=M) (Ring.inverse Z)) d ρ b ((1+(a-b)⁻¹)*(2*B)) :=
  let he := actual_rooted_budget d hd a b _ hb _ h.inverse.square
  constant_budget _ _ _ _ _ he.1 he.2

theorem correct (ha : 0 < a)
    (hd : ∀ i j, 0 ≤ d i j) (h0 : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (he : D+A*B ≤ q) (hs : q ≤ 1/2)
    (hz : Both (pure d a) (Z-Y) A) (hQ : Both (pure d a) Q B)
    (hp : Both (pure d a) (1-Y*Q) D) : Corrected d a Z Q B q := by
  obtain ⟨hw,_,hm⟩ := pure_geometry d a ha.le hd h0 ht
  have hE := bound_mono _ _ _ _ (curved_error (pure d a) (fun i j => zero_le_one.trans (hw i j))
    hm Z Y Q A B D hA hB hz.square hQ.square hp.square) he
  obtain ⟨hr,_,hi,hc,_⟩ := actual_curved_inverse d a 0 ha.le ha hd h0 ht
    Z Q q B hq (by linarith) hB hQ.square hE
  obtain ⟨hu,hf⟩ := inverse_from_right _ _ hr
  refine ⟨hu,hf,hE,?_,?_⟩
  · rw [hf]
    exact bound_mono _ _ _ _ hi ((div_le_iff₀ (by linarith : 0 < 1-q)).mpr
      (by nlinarith [mul_nonneg hB (sub_nonneg.mpr hs)]))
  · rw [hf]
    exact bound_mono _ _ _ _ hc ((div_le_iff₀ (by linarith : 0 < 1-q)).mpr
      (by nlinarith [mul_nonneg (mul_nonneg hB hq) (sub_nonneg.mpr hs)]))

def reserve (b C A B : ℝ) := (8/b^2)*(C*B) + A*B

theorem reserve_nonneg {C : ℝ} (b : ℝ) (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ reserve b C A B := by unfold reserve; positivity

theorem reserve_bound {C L : ℝ} (hl : 1 ≤ L) (hδ : 0 ≤ δ) (hc : 0 ≤ C) (hB : 0 ≤ B) (A : ℝ) :
    (8/b^2)*δ*L^6*(C*L^12*(B*L^14)) + A*δ*L^42*(B*L^14) ≤ reserve b C A B * δ * L^56 := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 32 ≤ 56))
    (by positivity : 0 ≤ (8/b^2)*(C*B)*δ)
  unfold reserve
  linarith only [h]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Corrected
#print axioms XuGap.MagneticGrid.SignedCell.Corrected.rooted
#print axioms XuGap.MagneticGrid.SignedCell.correct
#print axioms XuGap.MagneticGrid.SignedCell.reserve
#print axioms XuGap.MagneticGrid.SignedCell.reserve_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.reserve_bound

/-!
# A common disk for both occupied Grams
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open scoped Matrix.L2OpNorm
open XuGap.ActualNativeTorusLift
open Matrix

variable [Fintype I] [DecidableEq I] {ω : ℂ} {B : ℝ}

theorem shift_inverse {Z : Matrix I I ℂ} (h : IsUnit Z) (hk : ‖Ring.inverse Z‖ ≤ B)
    (hw : B * ‖ω‖ ≤ 1/2) :
    IsUnit (Z - ω • (1 : Matrix I I ℂ)) ∧ ‖Ring.inverse (Z - ω • (1 : Matrix I I ℂ))‖ ≤ 2*B := by
  apply perturb Z _ h hk
  have h0 := (norm_nonneg _).trans hk
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  refine (mul_le_mul_of_nonneg_left ((norm_smul_le ω (1 : Matrix I I ℂ)).trans ?_) h0).trans hw
  exact mul_le_of_le_one_right (norm_nonneg _) (unit_bound _)

omit [Fintype I] in
theorem atPoint_shift (F : Sym I I) (ω : ℂ) (x : Torus) :
    atPoint (F - ω • (1 : Sym I I)) x = atPoint F x - ω • 1 := by
  rw [←atPoint_one (I:=I) x]
  rfl

def Regular (F : Sym I I) (B : ℝ) : Prop :=
  ∀ x, IsUnit (atPoint F x) ∧ ‖Ring.inverse (atPoint F x)‖ ≤ B

theorem Regular.shift {F : Sym I I} (h : Regular F B) (hw : B*‖ω‖ ≤ 1/2) :
    Regular (F - ω • (1 : Sym I I)) (2*B) := by
  intro x
  rw [atPoint_shift]
  exact shift_inverse (h x).1 (h x).2 hw

variable [Fintype J] [DecidableEq J]

def Frame (W : Sym I J) (P : Sym J J) (B : ℝ) : Prop :=
  ∀ x, (atPoint P x)ᴴ = atPoint P x ∧
    ∃ Q : Matrix (J×Fin 4) (I×Fin 4) ℂ,
      atPoint W x * Q = 1 ∧ Q * atPoint W x = atPoint P x ∧ ‖Q‖ ≤ B

theorem Frame.grams [NeZero L] {W : Sym I J} {P : Sym J J} (h : Frame W P (B*(L:ℝ))) :
    Regular (W*Wᴴ) ((B^2+1)*(L:ℝ)^2) ∧ Regular (Wᴴ*W+1-P) ((B^2+1)*(L:ℝ)^2) := by
  constructor
  · intro x
    rw [atPoint_mul,atPoint_star]
    obtain ⟨hp,Q,h1,h2,hn⟩ := h x
    exact (frame_bounds _ Q _ h1 h2 hp (width (L:=L)) hn).1
  · intro x
    change IsUnit (atPoint (Wᴴ*W) x + atPoint (1 : Sym J J) x - atPoint P x) ∧
      ‖Ring.inverse (atPoint (Wᴴ*W) x + atPoint (1 : Sym J J) x - atPoint P x)‖ ≤ _
    rw [atPoint_mul,atPoint_star,atPoint_one]
    obtain ⟨hp,Q,h1,h2,hn⟩ := h x
    exact (frame_bounds _ Q _ h1 h2 hp (width (L:=L)) hn).2

theorem disk_le [NeZero L] (h : (B^2+1)*(L:ℝ)^2*‖ω‖ ≤ 1/2) : ‖ω‖ ≤ 1 := by
  have e : 1 ≤ (B^2+1)*(L:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ width)
  exact (le_mul_of_one_le_left (norm_nonneg _) e).trans (h.trans (by norm_num))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.shift_inverse
#print axioms XuGap.MagneticGrid.SignedCell.atPoint_shift
#print axioms XuGap.MagneticGrid.SignedCell.Regular
#print axioms XuGap.MagneticGrid.SignedCell.Regular.shift
#print axioms XuGap.MagneticGrid.SignedCell.Frame
#print axioms XuGap.MagneticGrid.SignedCell.Frame.grams
#print axioms XuGap.MagneticGrid.SignedCell.disk_le

/-!
# Inverse comparison without a supplied residual
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open scoped Matrix.L2OpNorm

variable [NeZero m] [NeZero L] [Fintype I] [DecidableEq I]
variable {V : Links m L} {p : Off L I} {X : Matrix (Node m I) (Node m I) ℂ}
variable {t T c A C D B : ℝ} {F G : Sym I I} {f : Extension I I}

theorem correct_lift (h : Matches V (rate L b) t p p X F (C*(L:ℝ)^12) (A*δ*(L:ℝ)^42))
    (k : Paid L (rate L b) t (coeff G) (B*(L:ℝ)^14)) (e : F*G = 1)
    (hb : 0 < b) (hd : 0 ≤ δ) (hv : loops V.A δ)
    (ht : 1 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hs : reserve b C A B * δ * (L:ℝ)^56 ≤ 1/2) :
    Corrected (dist p p) (rate L b) X (lift V p p (coeff G))
      (B*(L:ℝ)^14) (reserve b C A B * δ * (L:ℝ)^56) := by
  have ha := rate_pos (L:=L) hb
  have hQ := (lift_bound V p p ha.le (zero_le_one.trans ht) hi hi k).2
  have hP := inverse_error V p ha hd hv ht hi h.paid k e
  rw [rate_identity] at hP
  have h0 := reserve_nonneg b hC hA hB
  exact correct ha (dist_nonneg p p) (dist_diag p) (dist_triangle p p p)
    (by positivity) (by positivity) (by positivity) (reserve_bound width hd hC hB A)
    hs h.error hQ hP

def Resolved (V : Links m L) (p : Off L I) (a : ℝ)
    (X : Matrix (Node m I) (Node m I) ℂ) (F : Sym I I) (B q : ℝ) : Prop :=
  ∃ hu : ∀ x, IsUnit (atPoint F x),
    Corrected (dist p p) a X (lift V p p (coeff (inverseSymbol F hu))) B q

theorem Resolved.unit {q : ℝ} (h : Resolved V p a X F B q) : IsUnit X :=
  h.choose_spec.unit

theorem Resolved.inverse {q : ℝ} (h : Resolved V p a X F B q) :
    Both (weight m a p p) (Ring.inverse X) (2*B) :=
  h.choose_spec.inverse

theorem smaller_width (hb : 0 < b) (hbc : 4*b ≤ c/2) :
    3*b/(L:ℝ)^2 < c :=
  (div_le_self (by positivity) (one_le_pow₀ width)).trans_lt (by linarith)

theorem Strip.resolve (h : Strip F f c D) (hr : Regular F (B*(L:ℝ)^2))
    (hx : Both (weight m (rate L b) p p) (X-lift V p p (coeff F)) (A*δ*(L:ℝ)^42))
    (hb : 0 < b) (hbc : 4*b ≤ c/2) (hd : 0 ≤ δ) (hv : loops V.A δ)
    (ht : 1 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t) (hT : 0 ≤ T) (ht' : t ≤ T*(L:ℝ)^4)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hw : B * (4*(D/(c/4))*(4*b)) ≤ 1/2)
    (hs : reserve b (coverCost b T*(16*D)) A (coverCost b T*(32*B)) * δ * (L:ℝ)^56 ≤ 1/2) :
    Resolved V p (rate L b) X F (coverCost b T*(32*B)*(L:ℝ)^14)
      (reserve b (coverCost b T*(16*D)) A (coverCost b T*(32*B))*δ*(L:ℝ)^56) := by
  have hu := fun x => (hr x).1
  have h0 := zero_le_one.trans ht
  have hP := h.price hb hD h0 ht' (smaller_width hb hbc)
  have hQ := h.inverse_price hu (fun x => (hr x).2) (by linarith) hD hb hbc hw h0 ht'
  have hp := coverCost_nonneg hT b
  exact ⟨hu, correct_lift ⟨hP,hx⟩ hQ (symbol_inverse _ hu).1 hb hd hv ht hi hA
    (by positivity) (by positivity) hs⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.correct_lift
#print axioms XuGap.MagneticGrid.SignedCell.Resolved
#print axioms XuGap.MagneticGrid.SignedCell.Resolved.unit
#print axioms XuGap.MagneticGrid.SignedCell.Resolved.inverse
#print axioms XuGap.MagneticGrid.SignedCell.smaller_width
#print axioms XuGap.MagneticGrid.SignedCell.Strip.resolve

/-!
# One curvature threshold for the shifted resolvents
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open scoped Matrix.L2OpNorm

def directPrice (b T D : ℝ) := coverCost b T * (16*D)

def inversePrice (b T B : ℝ) := coverCost b T * (32*B)

def curvatureCost (b T D E B : ℝ) :=
  reserve b (directPrice b T D) (gramCost b (directPrice b T D) E) (inversePrice b T B)

structure Uniform (L : ℕ) (b c t T D E B δ : ℝ) : Prop where
  positive : 0 < b
  strip : 4*b ≤ c/2
  slots : 1 ≤ t
  volume : t ≤ T*(L:ℝ)^4
  cap : 0 ≤ D
  error : 0 ≤ E
  inverse : 0 ≤ B
  curvature : 0 ≤ δ
  small : δ*(L:ℝ)^18 ≤ 1
  near : B * (4*(D/(c/4))*(4*b)) ≤ 1/2
  correction : curvatureCost b T D E B * δ * (L:ℝ)^56 ≤ 1/2

variable [NeZero L] {t T c D E B : ℝ}

theorem Uniform.total (h : Uniform L b c t T D E B δ) : 0 ≤ T :=
  nonneg_of_mul_nonneg_left ((zero_le_one.trans h.slots).trans h.volume) (zero_lt_one.trans_le (one_le_pow₀ width))

theorem Uniform.direct (h : Uniform L b c t T D E B δ) : 0 ≤ directPrice b T D :=
  mul_nonneg (coverCost_nonneg h.total b) (mul_nonneg (by norm_num) h.cap)

theorem Uniform.price [Fintype I] [Fintype J] [DecidableEq J]
    {F : Sym I J} {f : Extension I J} {C : ℝ}
    (h : Uniform L b c t T D E B δ) (hf : Strip F f c C) (he : C ≤ D) :
    Paid L (rate L b) t (coeff F) (directPrice b T D*(L:ℝ)^12) :=
  (hf.mono he).price h.positive h.cap (zero_le_one.trans h.slots) h.volume
    (smaller_width h.positive h.strip)

variable [NeZero m] [Fintype I] [DecidableEq I] {V : Links m L} {p : Off L I}
variable {F : Sym I I} {f : Extension I I} {X : Matrix (Node m I) (Node m I) ℂ}

theorem Uniform.resolve {C : ℝ} {ω : ℂ} (h : Uniform L b c t T D E B δ)
    (hv : loops V.A δ) (hi : (Fintype.card I : ℝ)*12 ≤ t)
    (hf : Strip F f c C) (he : C + ‖ω‖ ≤ D)
    (hr : Regular (F - ω • (1 : Sym I I)) (B*(L:ℝ)^2))
    (hx : Both (weight m (rate L b) p p) (X-lift V p p (coeff F))
      (gramCost b (directPrice b T D) E * δ*(L:ℝ)^42)) :
    Resolved V p (rate L b) (X-ω • 1) (F-ω • (1 : Sym I I))
      (inversePrice b T B*(L:ℝ)^14) (curvatureCost b T D E B*δ*(L:ℝ)^56) := by
  have hP := h.price hf ((le_add_of_nonneg_right (norm_nonneg ω)).trans he)
  have hg := (hf.sub ((Strip.one c).smul ω)).mono (show C+‖ω‖*1 ≤ D by rwa [mul_one])
  apply hg.resolve hr _ h.positive h.strip h.curvature hv h.slots hi h.total h.volume
    (gramCost_nonneg b h.direct h.error) h.cap h.inverse h.near h.correction
  rw [lift_shift V p (rate_pos h.positive).le (zero_le_one.trans h.slots) hi hP,
    sub_sub_sub_cancel_right]
  exact hx

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.directPrice
#print axioms XuGap.MagneticGrid.SignedCell.inversePrice
#print axioms XuGap.MagneticGrid.SignedCell.curvatureCost
#print axioms XuGap.MagneticGrid.SignedCell.Uniform
#print axioms XuGap.MagneticGrid.SignedCell.Uniform.total
#print axioms XuGap.MagneticGrid.SignedCell.Uniform.direct
#print axioms XuGap.MagneticGrid.SignedCell.Uniform.price
#print axioms XuGap.MagneticGrid.SignedCell.Uniform.resolve

/-!
# Positive curvature and strip constants independent of all lattice sizes
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

variable {c T D E B : ℝ}

theorem half_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y ≤ (1/2)/(x+1)) : x*y ≤ 1/2 := by
  have h' := (le_div_iff₀ (by positivity : 0 < x+1)).mp h
  nlinarith

theorem uniform_threshold (hc : 0 < c) (ht : 0 ≤ T) (hd : 0 ≤ D)
    (he : 0 ≤ E) (hB : 0 ≤ B) :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧ ∀ (L : ℕ) [NeZero L] (t δ : ℝ),
      1 ≤ t → t ≤ T*(L:ℝ)^4 → 0 ≤ δ → δ*(L:ℝ)^56 ≤ ε →
      Uniform L b c t T D E B δ := by
  let x := B * (4*(D/(c/4))*4)
  have hx : 0 ≤ x := by unfold x; positivity
  let b := min (c/8) ((1/2)/(x+1))
  have hb : 0 < b := by unfold b; positivity
  have hm : 4*b ≤ c/2 := by
    have e : b ≤ c/8 := min_le_left _ _
    linarith
  have hv : B * (4*(D/(c/4))*(4*b)) ≤ 1/2 := by
    have eq : x*b = B * (4*(D/(c/4))*(4*b)) := by unfold x; ring
    rw [←eq]
    exact half_product hx hb.le (min_le_right _ _)
  let y := curvatureCost b T D E B
  have h0 := coverCost_nonneg ht b
  have h1 : 0 ≤ directPrice b T D := by unfold directPrice; positivity
  have hy : 0 ≤ y := reserve_nonneg b h1 (gramCost_nonneg b h1 he)
    (by unfold inversePrice; positivity)
  let ε := min 1 ((1/2)/(y+1))
  refine ⟨b,ε,hb,by unfold ε; positivity,?_⟩
  intro L _ t δ ht₀ ht₁ hδ hs
  have hp := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (width (L:=L))
    (by decide : 18 ≤ 56)) hδ).trans (hs.trans (min_le_left _ _))
  refine ⟨hb,hm,ht₀,ht₁,hd,he,hB,hδ,hp,hv,?_⟩
  rw [mul_assoc]
  exact half_product hy (by positivity) (hs.trans (min_le_right _ _))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.half_product
#print axioms XuGap.MagneticGrid.SignedCell.uniform_threshold
