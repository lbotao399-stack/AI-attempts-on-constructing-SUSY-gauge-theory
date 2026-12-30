import SignedCellInverse
import SignedCellCompression

/-!
# Simultaneous source and target complements for a chiral compression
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

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {W : Matrix I J ℂ} {Q : Matrix J I ℂ} {U : Matrix I I ℂ} {P : Matrix J J ℂ}

omit [DecidableEq I] in
theorem corner_formula (hw : W*Q=U) (hq : Q*W=P) (he : W*P=W)
    (hf : P*Q=Q) (hu : Uᴴ=U) (hp : Pᴴ=P) :
    IsUnit (Wᴴ*W+1-P) ∧ Ring.inverse (Wᴴ*W+1-P) = Q*Qᴴ+1-P := by
  have huq : U*W=W := by rw [←hw,Matrix.mul_assoc,hq,he]
  have hpp : P*P=P := by rw [←hq,←Matrix.mul_assoc,hq,hf,hq]
  have hwu : Wᴴ*U=Wᴴ := by rw [←hu,←conjTranspose_mul,huq]
  have hz : Wᴴ*W*(Q*Qᴴ)=P := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Wᴴ,hw,hwu,←conjTranspose_mul,hq,hp]
  have hy : Wᴴ*W*(1-P)=0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,he,sub_self]
  have hx : (1-P)*(Q*Qᴴ)=0 := by
    rw [←Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,hf,sub_self,Matrix.zero_mul]
  have hh : (1-P)*(1-P)=1-P := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hpp,sub_self,sub_zero]
  apply inverse_from_right
  rw [add_sub_assoc,add_sub_assoc,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    hz,hy,hx,hh,zero_add,add_zero,add_sub_cancel]

theorem corner_bound {B L : ℝ} (hw : W*Q=U) (hq : Q*W=P) (he : W*P=W)
    (hf : P*Q=Q) (hu : Uᴴ=U) (hp : Pᴴ=P) (hl : 1 ≤ L) (hn : ‖Q‖ ≤ B*L) :
    IsUnit (Wᴴ*W+1-P) ∧ ‖Ring.inverse (Wᴴ*W+1-P)‖ ≤ (B^2+1)*L^2 := by
  obtain ⟨h1,h2⟩ := corner_formula hw hq he hf hu hp
  have hpp : P*P=P := by rw [←hq,←Matrix.mul_assoc,hq,hf,hq]
  refine ⟨h1,?_⟩
  rw [h2,add_sub_assoc]
  refine (norm_add_le _ _).trans ((add_le_add (l2_opNorm_mul _ _)
    (complement P hpp hp)).trans ?_)
  rw [l2_opNorm_conjTranspose,←sq]
  have hz := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow] at hz
  nlinarith [one_le_pow₀ hl (n:=2)]

theorem other_corner_bound {B L : ℝ} (hw : W*Q=U) (hq : Q*W=P) (he : W*P=W)
    (hf : P*Q=Q) (hu : Uᴴ=U) (hp : Pᴴ=P) (hl : 1 ≤ L) (hn : ‖Q‖ ≤ B*L) :
    IsUnit (W*Wᴴ+1-U) ∧ ‖Ring.inverse (W*Wᴴ+1-U)‖ ≤ (B^2+1)*L^2 := by
  have h1 : Wᴴ*Qᴴ=P := by rw [←conjTranspose_mul,hq,hp]
  have h2 : Qᴴ*Wᴴ=U := by rw [←conjTranspose_mul,hw,hu]
  have h3 : Wᴴ*U=Wᴴ := by
    rw [←hu,←conjTranspose_mul,←hw,Matrix.mul_assoc,hq,he]
  have h4 : U*Qᴴ=Qᴴ := by
    rw [←hu,←conjTranspose_mul,←hw,←Matrix.mul_assoc,hq,hf]
  have h := corner_bound h1 h2 h3 h4 hp hu hl (by rw [l2_opNorm_conjTranspose]; exact hn :
    ‖Qᴴ‖ ≤ B*L)
  rwa [conjTranspose_conjTranspose] at h

def CornerFrame (W : Sym I J) (U : Sym I I) (P : Sym J J) (B : ℝ) : Prop :=
  ∀ x, (atPoint U x)ᴴ = atPoint U x ∧ (atPoint P x)ᴴ = atPoint P x ∧
    ∃ Q : Matrix (J×Fin 4) (I×Fin 4) ℂ, atPoint W x * Q = atPoint U x ∧
      Q * atPoint W x = atPoint P x ∧ atPoint W x * atPoint P x = atPoint W x ∧
      atPoint P x * Q = Q ∧ ‖Q‖ ≤ B

omit [Fintype I] in
theorem atPoint_complete (X Y : Sym I I) (x : Torus) :
    atPoint (X+1-Y) x = atPoint X x+1-atPoint Y x := by
  rw [←atPoint_one (I:=I) x]
  rfl

theorem CornerFrame.grams [NeZero L] {W : Sym I J} {U : Sym I I} {P : Sym J J} {B : ℝ}
    (h : CornerFrame W U P (B*(L:ℝ))) :
    Regular (W*Wᴴ+1-U) ((B^2+1)*(L:ℝ)^2) ∧ Regular (Wᴴ*W+1-P) ((B^2+1)*(L:ℝ)^2) := by
  constructor
  · intro x
    rw [atPoint_complete,atPoint_mul,atPoint_star]
    obtain ⟨hu,hp,Q,h1,h2,h3,h4,hn⟩ := h x
    exact other_corner_bound h1 h2 h3 h4 hu hp width hn
  · intro x
    rw [atPoint_complete,atPoint_mul,atPoint_star]
    obtain ⟨hu,hp,Q,h1,h2,h3,h4,hn⟩ := h x
    exact corner_bound h1 h2 h3 h4 hu hp width hn

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.corner_formula
#print axioms XuGap.MagneticGrid.SignedCell.corner_bound
#print axioms XuGap.MagneticGrid.SignedCell.other_corner_bound
#print axioms XuGap.MagneticGrid.SignedCell.CornerFrame
#print axioms XuGap.MagneticGrid.SignedCell.atPoint_complete
#print axioms XuGap.MagneticGrid.SignedCell.CornerFrame.grams

/-!
# Inverse on the two physical ranges and positivity of the completed determinant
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
variable {W : Matrix I J ℂ} {U : Matrix I I ℂ} {P : Matrix J J ℂ} {B : ℝ}

def compressed (W : Matrix I J ℂ) (U : Matrix I I ℂ) := Wᴴ*Ring.inverse (W*Wᴴ+1-U)

omit [DecidableEq J] in
theorem compressed_target (hu : U*U=U) (hw : U*W=W) (hz : IsUnit (W*Wᴴ+1-U)) :
    W*compressed W U=U := by
  apply hz.mul_right_cancel
  rw [compressed,Matrix.mul_assoc W,Matrix.mul_assoc Wᴴ,Ring.inverse_mul_cancel _ hz,
    Matrix.mul_one,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc,hw,hu,
    add_sub_cancel_right]

theorem compressed_source (hp : P*P=P) (hh : Pᴴ=P) (hu : U*U=U)
    (hw : U*W=W) (he : W*P=W)
    (hz : IsUnit (W*Wᴴ+1-U)) (hy : IsUnit (Wᴴ*W+1-P)) :
    compressed W U*W=P := by
  have hr : P*compressed W U=compressed W U := by
    have e : P*Wᴴ = Wᴴ := by rw [←hh,←conjTranspose_mul,he]
    rw [compressed,← Matrix.mul_assoc,e]
  have hx : (Wᴴ*W+1-P)*compressed W U = Wᴴ*U := by
    rw [Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,hr,Matrix.mul_assoc,
      compressed_target hu hw hz,add_sub_cancel_right]
  apply hy.mul_left_cancel
  rw [←Matrix.mul_assoc,hx,Matrix.mul_assoc,hw,Matrix.sub_mul,Matrix.add_mul,
    Matrix.one_mul,hp,Matrix.mul_assoc,he,add_sub_cancel_right]

omit [DecidableEq J] in
theorem compressed_norm (hu : U*U=U) (hh : Uᴴ=U) (hw : U*W=W)
    (hz : Excludes (W*Wᴴ+1-U) B) (hb : 0 < B) :
    ‖compressed W U‖^2 < 2*B := by
  have hZ : (W*Wᴴ+1-U).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_add,conjTranspose_one,
      (isHermitian_mul_conjTranspose_self W).eq,hh]
  have hm : (Ring.inverse (W*Wᴴ+1-U))ᴴ=Ring.inverse (W*Wᴴ+1-U) := by
    rw [←Matrix.nonsing_inv_eq_ringInverse]
    exact hZ.inv
  have e : (compressed W U)ᴴ * compressed W U = Ring.inverse (W*Wᴴ+1-U) * U := by
    conv_lhs => lhs; rw [compressed,conjTranspose_mul,conjTranspose_conjTranspose,hm]
    rw [Matrix.mul_assoc,compressed_target hu hw hz.unit]
  have hnorm : ‖U‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self U
    rw [hh,hu] at h
    nlinarith
  rw [sq,←l2_opNorm_conjTranspose_mul_self,e]
  exact lt_of_le_of_lt ((l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hnorm)) (hz.inverse_lt hZ hb)

omit [DecidableEq J] in
theorem completed_det (hu : U*U=U) (hh : Uᴴ=U) (hz : IsUnit (W*Wᴴ+1-U)) :
    0 < (W*Wᴴ+1-U).det := by
  have he : (1-U)*(1-U)ᴴ=1-U := by
    rw [conjTranspose_sub,conjTranspose_one,hh,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hu,sub_self,sub_zero]
  have h := (posSemidef_self_mul_conjTranspose W).add (posSemidef_self_mul_conjTranspose (1-U))
  rw [he,←add_sub_assoc] at h
  refine lt_of_le_of_ne ?_ ((isUnit_iff_isUnit_det _).mp hz).ne_zero.symm
  rw [h.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_nonneg fun i _ => by simpa using h.eigenvalues_nonneg i

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.compressed
#print axioms XuGap.MagneticGrid.SignedCell.compressed_target
#print axioms XuGap.MagneticGrid.SignedCell.compressed_source
#print axioms XuGap.MagneticGrid.SignedCell.compressed_norm
#print axioms XuGap.MagneticGrid.SignedCell.completed_det

/-!
# The same disk with the chiral target embedded in full spin space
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
variable {H₀ : Sym I I} {h₀ : Extension I I} {U : Matrix (Node m I) (Node m I) ℂ}

theorem corner_resolvent {ω : ℂ} (h : Uniform L b c t T (envelope D R) E B δ)
    (hd : 1 ≤ D) (hw : ‖ω‖ ≤ R)
    (hv : loops V.A δ) (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (hf : Strip F f c D) (hg : Strip G g c D)
    (hx : Both (weight m (rate L b) p q) (X-lift V p q (coeff F)) (E*δ*(L:ℝ)^18))
    (hp : Both (weight m (rate L b) q q) (P-lift V q q (coeff G)) (E*δ*(L:ℝ)^18))
    (hu : Strip H₀ h₀ c D) (hU : U=lift V p p (coeff H₀))
    (hr : Regular ((F*G)*(F*G)ᴴ+1-H₀-ω • (1 : Sym I I)) (B*(L:ℝ)^2))
    (hs : Regular ((F*G)ᴴ*(F*G)+1-G-ω • (1 : Sym J J)) (B*(L:ℝ)^2)) :
    let W := X*P
    let W₀ := F*G
    let M := inversePrice b T B*(L:ℝ)^14
    let r := curvatureCost b T (envelope D R) E B*δ*(L:ℝ)^56
    Resolved V p (rate L b) (W*Wᴴ+1-U-ω • 1) (W₀*W₀ᴴ+1-H₀-ω • (1 : Sym I I)) M r ∧
    Resolved V q (rate L b) (Wᴴ*W+1-P-ω • 1) (W₀ᴴ*W₀+1-G-ω • (1 : Sym J J)) M r := by
  intro W W₀ M r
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
  have hX' := (hX.add (Strip.one c)).sub hu
  have hT : W*Wᴴ+1-U-lift V p p (coeff (W₀*W₀ᴴ+1-H₀)) =
      W*Wᴴ-lift V p p (coeff (W₀*W₀ᴴ)) := by
    rw [lift_complete V p (rate_pos h.positive).le (zero_le_one.trans h.slots) hi
      (h.price hX (by unfold envelope; linarith)) (h.price hu h0),hU]
    abel
  exact ⟨h.resolve hv hi hX' (by unfold envelope; linarith) hr (by rw [hT]; exact h2.1),
    h.resolve hv hj hY (by unfold envelope; linarith) hs h2.2⟩

theorem corner_disk
    (h : Uniform L b c t T (envelope D 1) E (2*(B^2+1)) δ)
    (hd : 1 ≤ D)
    (hv : loops V.A δ) (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (hf : Strip F f c D) (hg : Strip G g c D)
    (hx : Both (weight m (rate L b) p q) (X-lift V p q (coeff F)) (E*δ*(L:ℝ)^18))
    (hp : Both (weight m (rate L b) q q) (P-lift V q q (coeff G)) (E*δ*(L:ℝ)^18))
    (hu : Strip H₀ h₀ c D) (hU : U=lift V p p (coeff H₀))
    (hr : CornerFrame (F*G) H₀ G (B*(L:ℝ))) :
    let W := X*P
    Excludes (W*Wᴴ+1-U) ((B^2+1)*(L:ℝ)^2) ∧
    Excludes (Wᴴ*W+1-P) ((B^2+1)*(L:ℝ)^2) := by
  intro W
  have k (ω : ℂ) (hω : (B^2+1)*(L:ℝ)^2*‖ω‖ ≤ 1/2) :
      IsUnit (W*Wᴴ+1-U-ω • 1) ∧ IsUnit (Wᴴ*W+1-P-ω • 1) := by
    obtain ⟨hu₀,hv'⟩ := hr.grams
    have hu' := hu₀.shift hω
    have hv'' := hv'.shift hω
    rw [←mul_assoc] at hu' hv''
    have hc := corner_resolvent h hd (disk_le hω) hv hi hj hf hg hx hp hu hU hu' hv''
    exact ⟨hc.1.unit,hc.2.unit⟩
  exact ⟨fun ω hω => (k ω hω).1,fun ω hω => (k ω hω).2⟩



open scoped ComplexOrder

theorem chiral_compression
    (h : Uniform L b c t T (envelope D 1) E (2*(B^2+1)) δ)
    (hd : 1 ≤ D)
    (hv : loops V.A δ) (hi : (Fintype.card I : ℝ)*12 ≤ t) (hj : (Fintype.card J : ℝ)*12 ≤ t)
    (hf : Strip F f c D) (hg : Strip G g c D)
    (hx : Both (weight m (rate L b) p q) (X-lift V p q (coeff F)) (E*δ*(L:ℝ)^18))
    (hp : Both (weight m (rate L b) q q) (P-lift V q q (coeff G)) (E*δ*(L:ℝ)^18))
    (hu : Strip H₀ h₀ c D) (hU : U=lift V p p (coeff H₀))
    (hr : CornerFrame (F*G) H₀ G (B*(L:ℝ)))
    (hid : P*P=P) (had : Pᴴ=P) (hit : U*U=U) (hat : Uᴴ=U) (hrow : U*X=X) :
    let W := X*P
    let Z := W*Wᴴ+1-U
    let Y := Wᴴ*W+1-P
    let Q := compressed W U
    Excludes Z ((B^2+1)*(L:ℝ)^2) ∧ Excludes Y ((B^2+1)*(L:ℝ)^2) ∧
    W*Q=U ∧ Q*W=P ∧ ‖Q‖^2 < 2*((B^2+1)*(L:ℝ)^2) ∧ 0 < Z.det := by
  intro W Z Y Q
  obtain ⟨hz,hy⟩ := corner_disk h hd hv hi hj hf hg hx hp hu hU hr
  have he : U*W=W := by unfold W; rw [←Matrix.mul_assoc,hrow]
  have hw : W*P=W := by unfold W; rw [Matrix.mul_assoc,hid]
  exact ⟨hz,hy,compressed_target hit he hz.unit,
    compressed_source hid had hit he hw hz.unit hy.unit,
    compressed_norm hit hat he hz
      (mul_pos (by positivity) (zero_lt_one.trans_le (one_le_pow₀ width))),
    completed_det hit hat hz.unit⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.corner_resolvent
#print axioms XuGap.MagneticGrid.SignedCell.corner_disk
#print axioms XuGap.MagneticGrid.SignedCell.chiral_compression
