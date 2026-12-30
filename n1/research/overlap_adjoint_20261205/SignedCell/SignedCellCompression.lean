import SignedCellInverse
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Both curved Gram resolvents from the two primitive kernels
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

variable [NeZero m] [NeZero L] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {V : Links m L} {p : Off L I} {q : Off L J}
variable {t T c D E B R : ℝ} {F : Sym I J} {G : Sym J J} {f : Extension I J} {g : Extension J J}
variable {X : Matrix (Node m I) (Node m J) ℂ} {P : Matrix (Node m J) (Node m J) ℂ}

def envelope (D R : ℝ) := D*D*(D*D)+1+D+R

theorem pair_resolvent {ω : ℂ} (h : Uniform L b c t T (envelope D R) E B δ)
    (hd : 1 ≤ D) (hw : ‖ω‖ ≤ R)
    (hv : loops V.A δ) (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (hf : Strip F f c D) (hg : Strip G g c D)
    (hx : Both (weight m (rate L b) p q) (X-lift V p q (coeff F)) (E*δ*(L:ℝ)^18))
    (hp : Both (weight m (rate L b) q q) (P-lift V q q (coeff G)) (E*δ*(L:ℝ)^18))
    (hr : Regular ((F*G)*(F*G)ᴴ-ω • (1 : Sym I I)) (B*(L:ℝ)^2))
    (hs : Regular ((F*G)ᴴ*(F*G)+1-G-ω • (1 : Sym J J)) (B*(L:ℝ)^2)) :
    let W := X*P
    let W₀ := F*G
    let U := inversePrice b T B*(L:ℝ)^14
    let r := curvatureCost b T (envelope D R) E B*δ*(L:ℝ)^56
    Resolved V p (rate L b) (W*Wᴴ-ω • 1) (W₀*W₀ᴴ-ω • (1 : Sym I I)) U r ∧
    Resolved V q (rate L b) (Wᴴ*W+1-P-ω • 1) (W₀ᴴ*W₀+1-G-ω • (1 : Sym J J)) U r := by
  intro W W₀ U r
  have hD := zero_le_one.trans hd
  have hR := (norm_nonneg _).trans hw
  have hDD : 1 ≤ D*D := one_le_mul_of_one_le_of_one_le hd hd
  have h0 : D ≤ envelope D R := by unfold envelope; nlinarith [sq_nonneg (D*D)]
  have h1 : D*D ≤ envelope D R := by unfold envelope; nlinarith
  have hW := hf.mul hg hD
  have h2 := gram_compare ⟨h.price hf h0,hx⟩ ⟨h.price hg h0,hp⟩ (h.price hW h1)
    h.positive h.direct h.error h.curvature hv h.slots hi hj h.small
  have hX := hW.mul hW.star (zero_le_one.trans hDD)
  have hY := ((hW.star.mul hW (zero_le_one.trans hDD)).add (Strip.one c)).sub hg
  exact ⟨h.resolve hv hi hX (by unfold envelope; linarith) hr h2.1,
    h.resolve hv hj hY (by unfold envelope; linarith) hs h2.2⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.envelope
#print axioms XuGap.MagneticGrid.SignedCell.pair_resolvent

/-!
# The excluded disk gives a dimension-free Hilbert space estimate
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
variable [Fintype I] [DecidableEq I] {Z : Matrix I I ℂ} {B : ℝ}

def Excludes (Z : Matrix I I ℂ) (B : ℝ) : Prop :=
  ∀ ω : ℂ, B*‖ω‖ ≤ 1/2 → IsUnit (Z-ω • (1 : Matrix I I ℂ))

theorem Excludes.unit (h : Excludes Z B) : IsUnit Z := by
  simpa using h 0 (by norm_num)

theorem Excludes.spectral (h : Excludes Z B) {ω : ℂ} (hω : ω ∈ spectrum ℂ Z) :
    1/2 < B*‖ω‖ := by
  by_contra! he
  have hu := (h ω he).neg
  rw [neg_sub,← Algebra.algebraMap_eq_smul_one] at hu
  exact (spectrum.mem_iff.mp hω) hu

theorem Excludes.inverse_spectral (h : Excludes Z B) {r : ℝ}
    (hr : r ∈ spectrum ℝ (Ring.inverse Z)) : |r| < 2*B := by
  have h' : r⁻¹ ∈ spectrum ℝ Z := by
    have hu := h.unit
    rw [← hu.unit_spec, Ring.inverse_unit] at hr
    exact (spectrum.inv₀_mem_iff (a:=hu.unit)).mpr hr
  have hz : r ≠ 0 := by
    rintro rfl
    rw [_root_.inv_zero] at h'
    exact (spectrum.zero_not_mem_iff ℝ).mpr h.unit h'
  have he := h.spectral (spectrum.algebraMap_mem ℂ h')
  change 1/2 < B * ‖(↑(r⁻¹) : ℂ)‖ at he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_inv,← div_eq_mul_inv,
    lt_div_iff₀ (abs_pos.mpr hz)] at he
  linarith

theorem Excludes.inverse_lt (h : Excludes Z B) (hz : Z.IsHermitian) (hb : 0 < B) :
    ‖Ring.inverse Z‖ < 2*B := by
  rcases isEmpty_or_nonempty I with hh|hh
  · rw [Subsingleton.elim (Ring.inverse Z) 0,norm_zero]
    positivity
  have he : IsSelfAdjoint (Ring.inverse Z) := by
    rw [← Matrix.nonsing_inv_eq_ringInverse]
    exact hz.inv
  letI : CStarAlgebra (Matrix I I ℂ) := { norm_mul_self_le := CStarRing.norm_mul_self_le }
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a:=Ring.inverse Z) he with hx|hx
  · simpa using h.inverse_spectral hx
  · simpa using h.inverse_spectral hx

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Excludes
#print axioms XuGap.MagneticGrid.SignedCell.Excludes.unit
#print axioms XuGap.MagneticGrid.SignedCell.Excludes.spectral
#print axioms XuGap.MagneticGrid.SignedCell.Excludes.inverse_spectral
#print axioms XuGap.MagneticGrid.SignedCell.Excludes.inverse_lt

/-!
# The exact occupied inverse, its norm and positivity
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

open scoped Matrix.L2OpNorm ComplexOrder
open Matrix
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {W : Matrix I J ℂ} {P : Matrix J J ℂ} {B : ℝ}

def right (W : Matrix I J ℂ) := Wᴴ*Ring.inverse (W*Wᴴ)

omit [DecidableEq J] in
theorem right_inverse (hu : IsUnit (W*Wᴴ)) : W*right W = 1 := by
  rw [right,← Matrix.mul_assoc,Ring.mul_inverse_cancel _ hu]

theorem left_inverse (hp : P*P=P) (hh : Pᴴ=P) (hw : W*P=W)
    (hu : IsUnit (W*Wᴴ)) (hv : IsUnit (Wᴴ*W+1-P)) :
    right W*W=P := by
  have hr : P*right W=right W := by
    have he : P*Wᴴ = Wᴴ := by rw [←hh,←conjTranspose_mul,hw]
    rw [right,← Matrix.mul_assoc,he]
  have hx : (Wᴴ*W+1-P)*right W = Wᴴ := by
    rw [Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,hr,Matrix.mul_assoc,
      right_inverse hu,Matrix.mul_one,add_sub_cancel_right]
  have hy : (Wᴴ*W+1-P)*P = Wᴴ*W := by
    rw [Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,hp,Matrix.mul_assoc,hw,add_sub_cancel_right]
  apply hv.mul_left_cancel
  rw [← Matrix.mul_assoc,hx,hy]

theorem right_norm_sq (hu : IsUnit (W*Wᴴ)) (hv : IsUnit (Wᴴ*W+1-P))
    (hp : P*P=P) (hh : Pᴴ=P) (hw : W*P=W) :
    ‖right W‖^2 = ‖Ring.inverse (W*Wᴴ)‖ := by
  have e := left_inverse hp hh hw hu hv
  have h := target_frame W (right W) (right_inverse hu) (by rw [e,hh])
  rw [h.2,l2_opNorm_conjTranspose_mul_self,sq]

theorem gram_positive (hu : IsUnit (W*Wᴴ)) : (W*Wᴴ).PosDef := by
  have hi : Function.Injective W.vecMul := by
    intro x y h
    have e := congrArg (fun v => v ᵥ* right W) h
    change x ᵥ* W ᵥ* right W = y ᵥ* W ᵥ* right W at e
    rwa [vecMul_vecMul,vecMul_vecMul,right_inverse hu,vecMul_one,vecMul_one] at e
  simpa only [Matrix.mul_one] using
    (PosDef.one (n:=J) (R:=ℂ)).mul_mul_conjTranspose_same (B:=W) hi

theorem compression (hp : P*P=P) (hh : Pᴴ=P) (hw : W*P=W)
    (hu : Excludes (W*Wᴴ) B) (hv : Excludes (Wᴴ*W+1-P) B) (hb : 0 < B) :
    W*right W = 1 ∧ right W*W=P ∧ ‖right W‖^2 < 2*B ∧ 0 < (W*Wᴴ).det := by
  refine ⟨right_inverse hu.unit,left_inverse hp hh hw hu.unit hv.unit,?_,
    (gram_positive hu.unit).det_pos⟩
  rw [right_norm_sq hu.unit hv.unit hp hh hw]
  exact hu.inverse_lt (isHermitian_mul_conjTranspose_self W) hb

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.right
#print axioms XuGap.MagneticGrid.SignedCell.right_inverse
#print axioms XuGap.MagneticGrid.SignedCell.left_inverse
#print axioms XuGap.MagneticGrid.SignedCell.right_norm_sq
#print axioms XuGap.MagneticGrid.SignedCell.gram_positive
#print axioms XuGap.MagneticGrid.SignedCell.compression

/-!
# Spectral exclusion and the physical occupied isomorphism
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

variable [NeZero m] [NeZero L] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {V : Links m L} {p : Off L I} {q : Off L J}
variable {t T c D E B R : ℝ} {F : Sym I J} {G : Sym J J} {f : Extension I J} {g : Extension J J}
variable {X : Matrix (Node m I) (Node m J) ℂ} {P : Matrix (Node m J) (Node m J) ℂ}
open scoped ComplexOrder

theorem occupied_disk
    (h : Uniform L b c t T (envelope D 1) E (2*(B^2+1)) δ)
    (hd : 1 ≤ D)
    (hv : loops V.A δ) (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (hf : Strip F f c D) (hg : Strip G g c D)
    (hx : Both (weight m (rate L b) p q) (X-lift V p q (coeff F)) (E*δ*(L:ℝ)^18))
    (hp : Both (weight m (rate L b) q q) (P-lift V q q (coeff G)) (E*δ*(L:ℝ)^18))
    (hr : Frame (F*G) G (B*(L:ℝ))) :
    let W := X*P
    Excludes (W*Wᴴ) ((B^2+1)*(L:ℝ)^2) ∧
    Excludes (Wᴴ*W+1-P) ((B^2+1)*(L:ℝ)^2) := by
  intro W
  have k (ω : ℂ) (hω : (B^2+1)*(L:ℝ)^2*‖ω‖ ≤ 1/2) :
      IsUnit (W*Wᴴ-ω • 1) ∧ IsUnit (Wᴴ*W+1-P-ω • 1) := by
    obtain ⟨hu,hv'⟩ := hr.grams
    have hu' := hu.shift hω
    have hv'' := hv'.shift hω
    rw [←mul_assoc] at hu' hv''
    have hc := pair_resolvent h hd (disk_le hω) hv hi hj hf hg hx hp hu' hv''
    exact ⟨hc.1.unit,hc.2.unit⟩
  exact ⟨fun ω hω => (k ω hω).1,fun ω hω => (k ω hω).2⟩

theorem occupied_isomorphism
    (h : Uniform L b c t T (envelope D 1) E (2*(B^2+1)) δ)
    (hd : 1 ≤ D)
    (hv : loops V.A δ) (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (hf : Strip F f c D) (hg : Strip G g c D)
    (hx : Both (weight m (rate L b) p q) (X-lift V p q (coeff F)) (E*δ*(L:ℝ)^18))
    (hp : Both (weight m (rate L b) q q) (P-lift V q q (coeff G)) (E*δ*(L:ℝ)^18))
    (hr : Frame (F*G) G (B*(L:ℝ)))
    (he : P*P=P) (hh : Pᴴ=P) :
    let W := X*P
    let Q := right W
    let Z := X*P*Xᴴ
    let Z' := P*Xᴴ*X*P+1-P
    Excludes Z ((B^2+1)*(L:ℝ)^2) ∧ Excludes Z' ((B^2+1)*(L:ℝ)^2) ∧
    W*Q=1 ∧ Q*W=P ∧ ‖Q‖^2 < 2*((B^2+1)*(L:ℝ)^2) ∧ 0 < Z.det := by
  dsimp only
  obtain ⟨hu,hv'⟩ := occupied_disk h hd hv hi hj hf hg hx hp hr
  rw [←occupied_target X P he hh,←occupied_source X P hh]
  have hl := width (L:=L)
  exact ⟨hu,hv', compression he hh (by rw [Matrix.mul_assoc,he]) hu hv'
    (mul_pos (by positivity) (zero_lt_one.trans_le (one_le_pow₀ hl)))⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.occupied_disk
#print axioms XuGap.MagneticGrid.SignedCell.occupied_isomorphism
