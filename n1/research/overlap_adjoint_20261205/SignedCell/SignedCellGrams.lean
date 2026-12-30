import SignedCellRow

/-!
# The signed pair hypotheses and their consequences in one endpoint weight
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

open Matrix
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeTorusLift (Torus)
open scoped Matrix.L2OpNorm

variable [NeZero m] [NeZero L]
variable {V : Links m L} {A : Config m}
variable {S : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
variable {C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}
variable {F : Sym Unit (Digit L)} {f : Extension Unit (Digit L)}
variable {D E c R B : ℝ}

variable {k l : ℕ}

structure PairData (V : Links m L) (A : Config m) (k l : ℕ)
    (S : Matrix (Node m Unit) (Node m (Digit L)) ℂ)
    (C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ)
    (F : Sym Unit (Digit L)) (f : Extension Unit (Digit L)) (b c D E R B δ : ℝ) : Prop where
  narrow : c ≤ nativeRate
  positive : 0 < c
  cap : 0 ≤ D
  error : 0 ≤ E
  bound : 0 ≤ R
  fine : loops V.A δ
  coarse : loops A δ
  straight : Compatible V A δ
  small : control L b c D E R B δ
  sign : loss δ ≤ 1/2
  strip : Strip F f c D
  graph : Both (weight m (rate L b) (digits L) (digits L)) C δ
  size : Both (weight m (rate L b) (anchor L) (digits L)) S (R*(L:ℝ)^18)
  matchColumn : Both (weight m (rate L b) (anchor L) (digits L))
    (S-lift V (anchor L) (digits L) (coeff F)) (E*δ*(L:ℝ)^18)
  frame : CornerFrame (freeTransfer F*pairBand L k l) (mask (retained L)) (pairBand L k l)
    (B*(L:ℝ))

variable (h : PairData V A k l S C F f b c D E R B δ)
include h

theorem PairData.row :
    Both (weight m (rate L b) (positions L) (positions L))
      (transfer S C-lift V (positions L) (positions L) (coeff (freeTransfer F)))
      (cellError E R*δ*(L:ℝ)^18) := by
  have hp := h.small.rate h.narrow
  have hd := (show Uniform _ _ _ _ _ _ _ _ _ from h.small).curvature
  have hm : 1+E+R ≤ cellError E R := le_add_of_nonneg_left coarse_nonneg
  exact (transfer_error h.strip h.positive h.cap hp.1.le hd h.bound
    h.graph h.size h.matchColumn).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm hd) (by positivity))

theorem PairData.projection :
    Both (weight m (rate L b) (positions L) (positions L))
      (pairProjection V A k l-lift V (positions L) (positions L) (coeff (pairBand L k l)))
      (cellError E R*δ*(L:ℝ)^18) := by
  have hp := h.small.rate h.narrow
  have hd := (show Uniform _ _ _ _ _ _ _ _ _ from h.small).curvature
  have hm : coarseCost ≤ cellError E R :=
    le_add_of_nonneg_right (by linarith [h.error,h.bound])
  have hn := cell_nonneg h.error h.bound
  exact (pair_error V A k l hp.1.le hp.2 hd h.fine h.straight h.coarse h.sign).mono
    ((mul_le_mul_of_nonneg_right hm hd).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ width)))

theorem PairData.rowStrip :
    Strip (freeTransfer F) (freeContinuation f) c (cellCap D) :=
  (transfer_strip h.strip).mono (by unfold cellCap; linarith [pair_one])

theorem PairData.pairStrip :
    Strip (pairBand L k l) (pairExtension L k l) c (cellCap D) :=
  ((pair_strip k l L).narrow h.narrow).mono (by unfold cellCap; linarith [h.cap])

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.PairData
#print axioms XuGap.MagneticGrid.SignedCell.PairData.row
#print axioms XuGap.MagneticGrid.SignedCell.PairData.projection
#print axioms XuGap.MagneticGrid.SignedCell.PairData.rowStrip
#print axioms XuGap.MagneticGrid.SignedCell.PairData.pairStrip

/-!
# Signed-cell compression, strict disk and original weighted resolvents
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

open Matrix
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeTorusLift (Torus)
open scoped Matrix.L2OpNorm

variable [NeZero m] [NeZero L]
variable {V : Links m L} {A : Config m}
variable {S : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
variable {C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}
variable {F : Sym Unit (Digit L)} {f : Extension Unit (Digit L)}
variable {D E c R B : ℝ}

variable {k l : ℕ}
variable (h : PairData V A k l S C F f b c D E R B δ)
include h

open scoped ComplexOrder

theorem PairData.isomorphism :
    let P := pairProjection V A k l
    let U := chiral m L
    let W := transfer S C * P
    let Z := W*Wᴴ+1-U
    let Y := Wᴴ*W+1-P
    let Q := compressed W U
    Excludes Z ((B^2+1)*(L:ℝ)^2) ∧ Excludes Y ((B^2+1)*(L:ℝ)^2) ∧
    W*Q=U ∧ Q*W=P ∧ ‖Q‖^2 < 2*((B^2+1)*(L:ℝ)^2) ∧ 0 < Z.det := by
  have hd := (show Uniform _ _ _ _ _ _ _ _ _ from h.small).curvature
  exact chiral_compression h.small (cell_one h.cap) h.fine ambient_slots ambient_slots h.rowStrip h.pairStrip
    h.row h.projection ((mask_strip (retained L) c).mono (cell_one h.cap))
    (lift_mask V (positions L) (retained L)).symm h.frame
    (pair_idem V A k l hd h.fine h.coarse (by linarith [h.sign]))
    (pair_self V A k l) (target_idem m L) (target_self m L) target_range

theorem PairData.resolvents {ω : ℂ} (hω : (B^2+1)*(L:ℝ)^2*‖ω‖ ≤ 1/2) :
    let P := pairProjection V A k l
    let U := chiral m L
    let W := transfer S C * P
    let W₀ := freeTransfer F * pairBand L k l
    let M := inversePrice b 24 (2*(B^2+1))*(L:ℝ)^14
    let r := curvatureCost b 24 (envelope (cellCap D) 1)
      (cellError E R) (2*(B^2+1))*δ*(L:ℝ)^56
    Resolved V (positions L) (rate L b) (W*Wᴴ+1-U-ω • 1)
      (W₀*W₀ᴴ+1-mask (retained L)-ω • (1 : Sym (Ambient L) (Ambient L))) M r ∧
    Resolved V (positions L) (rate L b) (Wᴴ*W+1-P-ω • 1)
      (W₀ᴴ*W₀+1-pairBand L k l-ω • (1 : Sym (Ambient L) (Ambient L))) M r := by
  intro P U W W₀ M r
  have hc : Uniform L b c (24*(L:ℝ)^4) 24 (envelope (cellCap D) 1)
      (cellError E R) (2*(B^2+1)) δ := h.small
  have h1 := h.frame.grams.1
  have h2 := h.frame.grams.2
  have ht := h1.shift hω
  have hs := h2.shift hω
  rw [←mul_assoc (2:ℝ) (B^2+1) ((L:ℝ)^2)] at ht hs
  exact corner_resolvent (B:=2*(B^2+1)) (ω:=ω) (U:=chiral m L)
    (p:=positions L) (q:=positions L) (P:=pairProjection V A k l) (X:=transfer S C)
    (H₀:=mask (retained L)) (F:=freeTransfer F) (G:=pairBand L k l) hc (cell_one h.cap) (disk_le hω)
    h.fine ambient_slots ambient_slots h.rowStrip h.pairStrip h.row h.projection
    ((mask_strip (retained L) c).mono (cell_one h.cap))
    (lift_mask V (positions L) (retained L)).symm ht hs

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.PairData.isomorphism
#print axioms XuGap.MagneticGrid.SignedCell.PairData.resolvents
