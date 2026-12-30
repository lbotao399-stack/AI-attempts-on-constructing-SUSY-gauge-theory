import SignedPressureSegment
import SignedPressureKernel

/-!
# The signed lift commutes with interpolation on the full segment
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [Fintype I] [DecidableEq I] {F : Sym I I} {f : Extension I I}
variable {u t T c D E B C : ℝ}

omit [Fintype I] in
theorem point_segment (u : ℝ) (F : Sym I I) (x : Torus) :
    atPoint (gramSegment u F) x = gramSegment u (atPoint F x) := by
  unfold gramSegment
  rw [← atPoint_one (I:=I) x]
  rfl

theorem Regular.segment (h : Regular F B) (hf : ∀ x, (atPoint F x).PosSemidef)
    (hb : 1 ≤ B) (hu : u ∈ Set.Icc (0:ℝ) 1) : Regular (gramSegment u F) B := by
  intro x
  rw [point_segment]
  exact gram_segment_bound (hf x) (h x).1 hb (h x).2 hu

theorem Strip.segment (h : Strip F f c D) (hd : 1 ≤ D) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Strip (gramSegment u F) (fun z => gramSegment u (f z)) c D := by
  apply ((h.smul (u:ℂ)).add ((Strip.one c).smul ((1-u:ℝ):ℂ))).mono
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu.1,
    abs_of_nonneg (sub_nonneg.mpr hu.2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hd)]

variable [NeZero m] [NeZero L] {V : Links m L} {p : Off L I}
variable {X : Matrix (Node m I) (Node m I) ℂ}

theorem lift_segment (V : Links m L) (p : Off L I) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hi : (Fintype.card I : ℝ)*12 ≤ t) (h : Paid L a t (coeff F) C) (u : ℝ) :
    lift V p p (coeff (gramSegment u F)) = gramSegment u (lift V p p (coeff F)) := by
  have hh := (lift_bound V p p ha ht hi hi h).1.hasSum.const_smul (u:ℂ)
  have hk := (one_sum V p).const_smul ((1-u:ℝ):ℂ)
  have e (r : Index) :
      coeff (gramSegment u F) r = (u:ℂ) • coeff F r + ((1-u:ℝ):ℂ) • coeff 1 r := by
    have eq := coeff_sub (gramSegment u F) (((1-u:ℝ):ℂ) • (1:Sym I I)) r
    unfold gramSegment at eq
    rw [add_sub_cancel_right,coeff_smul,coeff_smul _ (1:Sym I I)] at eq
    exact (eq_sub_iff_add_eq.mp eq).symm
  have he : HasSum (fun r => atom V p p r (coeff (gramSegment u F) r))
      (gramSegment u (lift V p p (coeff F))) := by
    simp_rw [e,atom_add,atom_smul]
    exact hh.add hk
  exact he.tsum_eq

theorem Matches.segment (h : Matches V a t p p X F C E) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hi : (Fintype.card I : ℝ)*12 ≤ t) (he : 0 ≤ E) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Both (weight m a p p) (gramSegment u X - lift V p p (coeff (gramSegment u F))) E := by
  rw [lift_segment V p ha ht hi h.paid,gramSegment,gramSegment,add_sub_add_right_eq_sub,←smul_sub]
  refine (h.error.smul (u:ℂ)).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
  exact mul_le_of_le_one_left he hu.2

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.point_segment
#print axioms XuGap.MagneticGrid.SignedCell.Regular.segment
#print axioms XuGap.MagneticGrid.SignedCell.Strip.segment
#print axioms XuGap.MagneticGrid.SignedCell.lift_segment
#print axioms XuGap.MagneticGrid.SignedCell.Matches.segment

/-!
# One real interpolation bound for a signed Gram on the original torus
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [NeZero m] [NeZero L] [Fintype I] [DecidableEq I]
variable {V : Links m L} {p : Off L I} {X : Matrix (Node m I) (Node m I) ℂ}
variable {u t T c D E B : ℝ} {F : Sym I I} {f : Extension I I}

structure GramComparison (V : Links m L) (p : Off L I) (X : Matrix (Node m I) (Node m I) ℂ)
    (F : Sym I I) (f : Extension I I) (b c t T D E B δ : ℝ) : Prop where
  scales : Uniform L b c t T D E B δ
  slots : (Fintype.card I : ℝ)*12 ≤ t
  cap : 1 ≤ D
  floor : 1 ≤ B*(L:ℝ)^2
  fine : loops V.A δ
  strip : Strip F f c D
  regular : Regular F (B*(L:ℝ)^2)
  positive : ∀ x, (atPoint F x).PosSemidef
  actual : X.PosSemidef
  comparison : Both (weight m (rate L b) p p) (X-lift V p p (coeff F))
    (gramCost b (directPrice b T D) E*δ*(L:ℝ)^42)

variable (h : GramComparison V p X F f b c t T D E B δ)
include h

theorem GramComparison.matching :
    Matches V (rate L b) t p p X F (directPrice b T D*(L:ℝ)^12)
      (gramCost b (directPrice b T D) E*δ*(L:ℝ)^42) :=
  ⟨h.scales.price h.strip le_rfl,h.comparison⟩

theorem GramComparison.ray (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Resolved V p (rate L b) (gramSegment u X) (gramSegment u F)
      (inversePrice b T B*(L:ℝ)^14) (curvatureCost b T D E B*δ*(L:ℝ)^56) := by
  have hs := h.scales
  have he := gramCost_nonneg b hs.direct hs.error
  have hd := hs.curvature
  exact (h.strip.segment h.cap hu).resolve (h.regular.segment h.positive h.floor hu)
    (h.matching.segment (rate_pos hs.positive).le (zero_le_one.trans hs.slots) h.slots
      (by positivity) hu)
    hs.positive hs.strip hd h.fine hs.slots h.slots hs.total hs.volume
    he hs.cap hs.inverse hs.near hs.correction

theorem GramComparison.unit : IsUnit X := by
  have hh := (h.ray (u:=1) ⟨zero_le_one,le_rfl⟩).unit
  simpa [gramSegment] using hh

theorem GramComparison.direct :
    Both (weight m (rate L b) p p) (X-1)
      (directPrice b T D*(L:ℝ)^12+gramCost b (directPrice b T D) E*δ*(L:ℝ)^42+1) := by
  have hs := h.scales
  have hh := h.matching.actual (rate_pos hs.positive).le (zero_le_one.trans hs.slots) h.slots h.slots
  rw [sub_eq_add_neg]
  apply hh.add _ (fun _ _ => (Real.exp_pos _).le)
  exact (identity_both (fun i => by rw [weight,dist_diag,mul_zero,Real.exp_zero])).neg

theorem GramComparison.logarithm :
    Both (weight m (rate L b) p p) (gramLog X)
      ((1+2*(2*(inversePrice b T B*(L:ℝ)^14))) *
      Real.log (1+(directPrice b T D*(L:ℝ)^12+gramCost b (directPrice b T D) E*δ*(L:ℝ)^42+1))) := by
  have hs := h.scales
  have ha : 0 ≤ rate L b := (rate_pos hs.positive).le
  have hc := hs.direct
  have hd := hs.curvature
  have he := gramCost_nonneg b hc hs.error
  have hb : 0 ≤ inversePrice b T B :=
    mul_nonneg (coverCost_nonneg hs.total b) (mul_nonneg (by norm_num) hs.inverse)
  exact log_kernel_bound h.actual h.unit (fun _ _ => (Real.exp_pos _).le)
    (fun i => by rw [weight,dist_diag,mul_zero,Real.exp_zero]) (weight_mul ha p p p)
    (by positivity) (by positivity) h.direct (fun _ hu => (h.ray hu).inverse)

theorem GramComparison.logdet :
    Real.log X.det.re = ∑ i, (gramLog X i i).re := gramLog_re_diagonal h.actual h.unit

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.GramComparison
#print axioms XuGap.MagneticGrid.SignedCell.GramComparison.matching
#print axioms XuGap.MagneticGrid.SignedCell.GramComparison.ray
#print axioms XuGap.MagneticGrid.SignedCell.GramComparison.unit
#print axioms XuGap.MagneticGrid.SignedCell.GramComparison.direct
#print axioms XuGap.MagneticGrid.SignedCell.GramComparison.logarithm
#print axioms XuGap.MagneticGrid.SignedCell.GramComparison.logdet

/-!
# Positivity on both sides of the augmented transfer
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [Fintype I] [DecidableEq I] {W U P : Sym I I} {B D : ℝ}

theorem gram_psd_source (W P : Matrix I I ℂ) (hp : P*P=P) (hh : Pᴴ=P) :
    (Wᴴ*W+1-P).PosSemidef := by
  simpa only [conjTranspose_conjTranspose] using gram_psd Wᴴ P hp hh

theorem CornerFrame.positive (h : CornerFrame W U P B) (x : Torus) :
    (atPoint (W*Wᴴ+1-U) x).PosSemidef ∧ (atPoint (Wᴴ*W+1-P) x).PosSemidef := by
  obtain ⟨hu,hp,Q,h1,h2,h3,h4,-⟩ := h x
  have hs : atPoint P x * atPoint P x = atPoint P x := by
    calc
      _ = Q*atPoint W x*atPoint P x := by rw [h2]
      _ = _ := by rw [Matrix.mul_assoc,h3,h2]
  have ht : atPoint U x * atPoint U x = atPoint U x := by
    rw [←h1,Matrix.mul_assoc,←Matrix.mul_assoc Q,h2,h4]
  rw [atPoint_complete,atPoint_complete,atPoint_mul,atPoint_mul,atPoint_star]
  exact ⟨gram_psd _ _ ht hu,gram_psd_source _ _ hs hp⟩

theorem regular_twice (h : Regular W B) (hb : 0 ≤ B) : Regular W (2*B) :=
  fun x => ⟨(h x).1,(h x).2.trans (by linarith)⟩

theorem frame_unit [NeZero L] (B : ℝ) : 1 ≤ 2*(B^2+1)*(L:ℝ)^2 :=
  one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg B]) (one_le_pow₀ width)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.gram_psd_source
#print axioms XuGap.MagneticGrid.SignedCell.CornerFrame.positive
#print axioms XuGap.MagneticGrid.SignedCell.regular_twice
#print axioms XuGap.MagneticGrid.SignedCell.frame_unit
