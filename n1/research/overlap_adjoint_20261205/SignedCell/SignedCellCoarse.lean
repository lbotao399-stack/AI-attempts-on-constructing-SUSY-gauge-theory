import SignedCellProjector

/-!
# Equality of all cover windings and the coarse metric bound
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

open XuGap.ActualStationaryAPSpinCocycle948
open XuGap.ActualStationaryDeckCharacter948

variable [NeZero m] [NeZero L]

theorem wind_place (p : Off L I) (q : Off L J) (x : Site m) (i : I) (j : J)
    (r : Index) (μ : Fin 4) :
    ActualStationaryAPSpinCocycle948.wind (place p x i) (jump p q i j r) μ = ActualStationaryAPSpinCocycle948.wind x r μ := by
  have ht : ((m*L:ℕ):ℤ) ≠ 0 := by exact_mod_cast NeZero.ne (m*L)
  apply mul_left_cancel₀ ht
  rw [wind_num,jump_end,Nat.cast_mul,mul_right_comm,wind_num]
  have h1 : (place p x i μ).val = (x μ).val * L + (p i μ).val :=
    place_val x (p i) μ
  have h2 : (place q (torusShift m x r) j μ).val = (torusShift m x r μ).val * L + (q j μ).val :=
    place_val _ (q j) μ
  rw [h1,h2,jump]
  push_cast
  ring

theorem phase_place (χ : Fin 4 → ℂ) (p : Off L I) (q : Off L J)
    (x : Site m) (i : I) (j : J) (r : Index) :
    phase χ (place p x i) (jump p q i j r) = phase χ x r := by
  simp only [phase,wind_place]

def anchor (L : ℕ) [NeZero L] : Off L Unit := fun _ _ => 0

def stretch (L : ℕ) (r : Index) : Index := fun μ => r μ * L

omit [NeZero L] in
theorem stretch_add (L : ℕ) (r s : Index) : stretch L (r+s) = stretch L r + stretch L s := by
  funext μ
  simp [stretch,add_mul]

omit [NeZero L] in
theorem stretch_length (L : ℕ) (r : Index) : indexLength (stretch L r) = L*indexLength r := by
  unfold indexLength
  simp only [stretch,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast,← Finset.sum_mul]
  rw [mul_comm]

theorem anchor_jump (i j : Unit) (r : Index) :
    jump (anchor L) (anchor L) i j r = stretch L r := by
  funext μ
  simp [jump,anchor,stretch]

omit [NeZero m] in
theorem anchor_end (x : Site m) (r : Index) :
    torusShift (m*L) (place (anchor L) x ()) (stretch L r) =
      place (anchor L) (torusShift m x r) () := by
  rw [←anchor_jump () (),jump_end]

theorem anchor_distance (x y : Node m Unit) :
    dist (anchor L) (anchor L) x y ≤ (L:ℝ)*torusNatDist m x.1 y.1 := by
  obtain ⟨r,hr,he⟩ := torusNatDist_spec m x.1 y.1
  have h := torusNatDist_le (m*L) (place (anchor L) x.1 x.2.1)
    (place (anchor L) y.1 y.2.1) (stretch L r) (by
      rw [←anchor_jump x.2.1 y.2.1,jump_end,hr])
  unfold dist
  rw [←he,indexNatLength_cast,←stretch_length,←indexNatLength_cast]
  exact_mod_cast h

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.wind_place
#print axioms XuGap.MagneticGrid.SignedCell.phase_place
#print axioms XuGap.MagneticGrid.SignedCell.anchor
#print axioms XuGap.MagneticGrid.SignedCell.stretch
#print axioms XuGap.MagneticGrid.SignedCell.stretch_add
#print axioms XuGap.MagneticGrid.SignedCell.stretch_length
#print axioms XuGap.MagneticGrid.SignedCell.anchor_jump
#print axioms XuGap.MagneticGrid.SignedCell.anchor_end
#print axioms XuGap.MagneticGrid.SignedCell.anchor_distance

/-!
# Subdivision of each coarse step preserves the literal order word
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

open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacter948

def segment (L : ℕ) (s : Step) : List Step := List.replicate L s

theorem segment_add (h j : ℕ) (s : Step) :
    segment h s ++ segment j s = segment (h+j) s := by
  induction h with
  | zero => simp [segment]
  | succ h ih =>
    unfold segment at *
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,List.cons_append,ih]

theorem segment_repeat (k L : ℕ) (s : Step) :
    (List.replicate k s).flatMap (segment L) = segment (k*L) s := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [List.replicate_succ,List.flatMap_cons,ih,segment_add,Nat.succ_mul,add_comm]

theorem segment_displacement (L : ℕ) (s : Step) :
    displacement stepVector (segment L s) = stretch L (stepVector s) := by
  unfold displacement segment
  rw [List.map_replicate,List.sum_replicate]
  funext μ
  simp [stretch,nsmul_eq_mul,mul_comm]

theorem segment_run [NeZero L] (r : Index) (μ : Fin 4) :
    (axisRun r μ).flatMap (segment L) = axisRun (stretch L r) μ := by
  have h : (0:ℤ) < L := by exact_mod_cast (NeZero.pos L)
  have hs : 0 ≤ r μ * (L:ℤ) ↔ 0 ≤ r μ := mul_nonneg_iff_of_pos_right h
  unfold axisRun
  rw [segment_repeat]
  simp [stretch,segment,Int.natAbs_mul,hs]

theorem segment_word [NeZero L] (r : Index) (σ : AxisOrder) :
    (orderWord r σ).flatMap (segment L) = orderWord (stretch L r) σ := by
  simp only [orderWord,List.flatMap_append,segment_run]

variable [NeZero m] [NeZero L]

def straight (A : Config (m*L)) (x : Site m) (s : Step) : COp :=
  gridPath (m*L) (nativeStep A) (place (anchor L) x ()) (segment L s)

theorem straight_path (A : Config (m*L)) (x : Site m) (l : List Step) :
    gridPath m (straight (m:=m) (L:=L) A) x l =
      gridPath (m*L) (nativeStep A) (place (anchor L) x ()) (l.flatMap (segment L)) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [List.flatMap_cons,gridPath_append,segment_displacement,anchor_end,gridPath,ih]
    rfl

theorem straight_order (A : Config (m*L)) (x : Site m) (r : Index) :
    orderTransport m (straight (m:=m) (L:=L) A) x r =
      physicalOrderTransport (m*L) (nativeU A) (place (anchor L) x ()) (stretch L r) := by
  simp only [orderTransport,straight_path,segment_word]
  rfl

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.segment
#print axioms XuGap.MagneticGrid.SignedCell.segment_add
#print axioms XuGap.MagneticGrid.SignedCell.segment_repeat
#print axioms XuGap.MagneticGrid.SignedCell.segment_displacement
#print axioms XuGap.MagneticGrid.SignedCell.segment_run
#print axioms XuGap.MagneticGrid.SignedCell.segment_word
#print axioms XuGap.MagneticGrid.SignedCell.straight
#print axioms XuGap.MagneticGrid.SignedCell.straight_path
#print axioms XuGap.MagneticGrid.SignedCell.straight_order

/-!
# One straight-link discrepancy per coarse step, with the same spin line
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

open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacter948

theorem path_telescopes {R : Type*} [NormedRing R] [NormOneClass R] (m : ℕ) (A B : Site m → Step → R)
    (hA : ∀ x s, ‖A x s‖ ≤ 1) (hB : ∀ x s, ‖B x s‖ ≤ 1)
    (h : ∀ x s, ‖A x s - B x s‖ ≤ δ) (x : Site m) (l : List Step) :
    ‖gridPath m A x l - gridPath m B x l‖ ≤ (l.length:ℝ)*δ := by
  induction l generalizing x with
  | nil => simp [gridPath]
  | cons s l ih =>
    let y := torusShift m x (stepVector s)
    have he (u v w z : R) : u*w-v*z = (u-v)*w + v*(w-z) := by
      rw [sub_mul,mul_sub]; abel
    rw [gridPath,gridPath,he,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ δ]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (gridPath_norm m A hA y l)).trans (h _ _))
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hB _ _)).trans (ih y))

variable [NeZero m] [NeZero L]

def Compatible (V : Links m L) (A : Config m) (δ : ℝ) : Prop :=
  ∀ x s, ‖nativeStep A x s - straight (m:=m) (L:=L) V.A x s‖ ≤ δ

variable {V : Links m L} {A : Config m}

theorem Compatible.ordered (h : Compatible V A δ) (hd : 0 ≤ δ) (x : Site m) (r : Index) :
    ‖physicalOrderTransport m (nativeU A) x r -
      physicalOrderTransport (m*L) (nativeU V.A) (place (anchor L) x ()) (stretch L r)‖ ≤
      indexLength r * δ := by
  rw [←straight_order]
  change ‖orderTransport m (nativeStep A) x r - _‖ ≤ _
  unfold orderTransport
  rw [←avgOrders_sub]
  apply avgOrders_norm _ _ (mul_nonneg (length_nonneg _) hd)
  intro σ
  rw [←orderWord_length r σ]
  exact path_telescopes m _ _ (native_norm A)
    (fun y s => gridPath_norm (m*L) (nativeStep V.A) (native_norm V.A) _ _) h x _

theorem Compatible.signed (h : Compatible V A δ) (hd : 0 ≤ δ) (x : Site m) (r : Index) :
    ‖physicalOrderTransport m (charU V.χ (nativeU A)) x r -
      travel V (anchor L) (anchor L) x () () r‖ ≤ indexLength r * δ := by
  have hχ : ∀ μ, V.χ μ ≠ 0 := fun μ => norm_ne_zero_iff.mp (by rw [V.unit]; norm_num)
  rw [travel,char_physical_order V.χ hχ,char_physical_order V.χ hχ,phase_place,
    anchor_jump]
  let F := physicalOrderTransport m (nativeU A) x r
  let G := physicalOrderTransport (m*L) (nativeU V.A) (place (anchor L) x ()) (stretch L r)
  change ‖phase V.χ x r • F - phase V.χ x r • G‖ ≤ _
  rw [show phase V.χ x r • F - phase V.χ x r • G = phase V.χ x r • (F-G)
    from (smul_sub _ _ _).symm,phase_op_norm _ (ActualStationaryDeckCharacter948.phase_norm V.χ V.unit _ _)]
  exact h.ordered hd x r

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.path_telescopes
#print axioms XuGap.MagneticGrid.SignedCell.Compatible
#print axioms XuGap.MagneticGrid.SignedCell.Compatible.ordered
#print axioms XuGap.MagneticGrid.SignedCell.Compatible.signed

/-!
# The coarse complementary band and its uniform analytic extension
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

open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
open XuGap.ActualNativeQColor (QColor QColor_summable)
open XuGap.ActualNativeBandSignConvolution
open XuGap.ActualMagneticTransportedConvolution (transportedKernel transportedKernel_term_norm)
open Matrix

open scoped Matrix.L2OpNorm

def reduced (k : ℕ) (r : Index) : Matrix Unit Unit SOp := fun _ _ => QOp k r

theorem native_bill (k : ℕ) :
    Summable (fun r => bill nativeRate r (QOp k r)) ∧
    (∑' r, bill nativeRate r (QOp k r)) ≤ nativeMoment 1 := by
  constructor
  · simpa only [bill,nativeRate,pow_one] using QOp_weighted_summable k 1
  · simpa only [bill,nativeRate,nativeMoment,pow_one] using QOp_weighted_uniform k 1

theorem reduced_coeff (k : ℕ) : coeff (assemble (reduced k)) = reduced k :=
  assemble_coeff (fun _ _ => bill_summable nativeRate_nonneg (native_bill k).1)

theorem reduced_strip (k : ℕ) :
    Strip (assemble (reduced k)) (extendKernel (reduced k)) nativeRate (4*nativeMoment 1) := by
  apply assemble_strip nativeRate_nonneg (nativeMoment_nonneg 1)
    (fun _ _ => (native_bill k).1)
  · intro i
    simpa [reduced] using (native_bill k).2
  · intro j
    simpa [reduced] using (native_bill k).2

def coarseBand (k : ℕ) : Sym Unit Unit :=
  (1/2:ℂ) • (1+assemble (reduced k))

def coarseExtension (k : ℕ) : Extension Unit Unit :=
  fun z => (1/2:ℂ) • (1+extendKernel (reduced k) z)

theorem coarse_strip (k : ℕ) :
    Strip (coarseBand k) (coarseExtension k) nativeRate ((1+4*nativeMoment 1)/2) := by
  have h := ((Strip.one nativeRate).add (reduced_strip k)).smul (1/2)
  apply h.mono
  norm_num
  linarith

def unroot (m : ℕ) : Node m Unit ≃ FullIndex m where
  toFun x := (x.1,x.2.2)
  invFun y := (y.1,(),y.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [NeZero m] (V : Links m L) (A : Config m) (k : ℕ)

def coarseEmpty (V : Links m L) (A : Config m) (k : ℕ) :=
  (1-occupied V.χ V.unit k A).submatrix (unroot m) (unroot m)

theorem coarse_self : (coarseEmpty V A k)ᴴ = coarseEmpty V A k := by
  rw [coarseEmpty,conjTranspose_submatrix,conjTranspose_sub,conjTranspose_one,occupied_self]

theorem coarse_idem (hd : 0 ≤ δ) (hv : loops A δ) (hs : loss δ < 1) :
    coarseEmpty V A k * coarseEmpty V A k = coarseEmpty V A k := by
  rw [coarseEmpty,submatrix_mul_equiv,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,occupied_idem _ _ _ _ hd hv hs,sub_self,sub_zero]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.reduced
#print axioms XuGap.MagneticGrid.SignedCell.native_bill
#print axioms XuGap.MagneticGrid.SignedCell.reduced_coeff
#print axioms XuGap.MagneticGrid.SignedCell.reduced_strip
#print axioms XuGap.MagneticGrid.SignedCell.coarseBand
#print axioms XuGap.MagneticGrid.SignedCell.coarseExtension
#print axioms XuGap.MagneticGrid.SignedCell.coarse_strip
#print axioms XuGap.MagneticGrid.SignedCell.unroot
#print axioms XuGap.MagneticGrid.SignedCell.coarseEmpty
#print axioms XuGap.MagneticGrid.SignedCell.coarse_self
#print axioms XuGap.MagneticGrid.SignedCell.coarse_idem

/-!
# Absolute path comparison of the curved signed coarse kernel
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

open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
open XuGap.ActualNativeQColor (QColor QColor_summable)
open XuGap.ActualNativeBandSignConvolution
open XuGap.ActualMagneticTransportedConvolution (transportedKernel transportedKernel_term_norm)
open Matrix

variable [NeZero m] [NeZero L] (V : Links m L) (A : Config m) (k : ℕ)

def coarseTerm (V : Links m L) (A : Config m) (k : ℕ) (r : Index) :
    Matrix (Node m Unit) (Node m Unit) ℂ :=
  block r (fun x _ _ => QColor k r * physicalOrderTransport m (charU V.χ (nativeU A)) x r)

omit [NeZero L] in
theorem coarse_sum :
    HasSum (coarseTerm V A k)
      ((charSignSource V.χ k A).submatrix (unroot m) (unroot m)) := by
  apply Pi.hasSum.mpr
  intro x
  apply Pi.hasSum.mpr
  intro y
  let U := charU V.χ (nativeU A)
  let f := fun z : Index => if torusShift m x.1 z = y.1 then
    QColor k z * physicalOrderTransport m U x.1 z else 0
  have hs : Summable f := Summable.of_norm_bounded _ (QColor_summable k)
    (transportedKernel_term_norm (torusShift m) (physicalOrderTransport m U)
      (QColor k) (physicalOrderTransport_norm _ _ (charU_norm V.χ V.unit _ (native_norm A))) x.1 y.1)
  have hm := (spinRead x.2.2 y.2.2).hasSum hs.hasSum
  have he : (fun r => coarseTerm V A k r x y) = fun r => spinRead x.2.2 y.2.2 (f r) := by
    funext r
    simp only [coarseTerm,block,f,U,show torusShift m x.1 r = y.1 ↔ y.1 = torusShift m x.1 r from eq_comm]
    split
    · rfl
    · rw [map_zero]
  rw [he]
  exact hm

def linkPrice := 12 * Real.exp (4*nativeRate)

omit [NeZero m] [NeZero L] in
theorem link_nonneg : 0 ≤ linkPrice := by unfold linkPrice; positivity

omit [NeZero m] [NeZero L] in
theorem coarse_bill (ha : a*L ≤ nativeRate) (hd : 0 ≤ δ) (r : Index) (T : SOp) :
    12 * Real.exp (a * reach L r) * (‖T‖ * (indexLength r * δ)) ≤
      (linkPrice*δ)*bill nativeRate r T := by
  have hn := length_nonneg r
  have he : Real.exp (a * reach L r) ≤ Real.exp (4*nativeRate)*Real.exp (nativeRate*indexLength r) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold reach
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 4+indexLength r)).trans_eq (by ring)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 12))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show indexLength r ≤ 1+indexLength r by linarith) hd) (norm_nonneg T))
    (by positivity) (by positivity)).trans_eq (by unfold linkPrice bill; ring)

theorem coarse_term_error (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (hd : 0 ≤ δ) (h : Compatible V A δ) (r : Index) :
    Both (weight m a (anchor L) (anchor L))
      (coarseTerm V A k r - atom V (anchor L) (anchor L) r (reduced k r))
      ((linkPrice*δ)*bill nativeRate r (QOp k r)) := by
  have hi : (Fintype.card Unit : ℝ)*12 ≤ 12 := by simp
  have hn := length_nonneg r
  rw [coarseTerm,atom,block_sub]
  refine (block_bound ha hi hi _ _ _ _
    (by positivity : 0 ≤ ‖QOp k r‖ * (indexLength r * δ)) ?_).mono (coarse_bill hl hd r _)
  rintro x ⟨⟩ ⟨⟩
  simp only [carried,reduced,QColor,←mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul (spinLift_norm _) (h.signed hd x r)
    (norm_nonneg _) (norm_nonneg _))

theorem coarse_difference (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (hd : 0 ≤ δ) (h : Compatible V A δ) :
    let R := fun r => atom V (anchor L) (anchor L) r (reduced k r)
    Summable R ∧ Both (weight m a (anchor L) (anchor L))
      ((charSignSource V.χ k A).submatrix (unroot m) (unroot m) - ∑' r, R r)
      ((linkPrice*δ)*nativeMoment 1) := by
  intro R
  have hc := mul_nonneg link_nonneg hd
  obtain ⟨hs,he⟩ := Both.series (weight_ge ha (anchor L) (anchor L))
    (fun r => mul_nonneg hc (bill_nonneg nativeRate r (QOp k r)))
    ((native_bill k).1.mul_left (linkPrice*δ)) (coarse_term_error V A k ha hl hd h)
  have ht := coarse_sum V A k
  have hr : Summable R := by
    simpa only [R,sub_sub_cancel] using ht.summable.sub hs
  refine ⟨hr,?_⟩
  rw [←ht.tsum_eq,←ht.summable.tsum_sub hr]
  refine he.mono ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (native_bill k).2 hc

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.coarseTerm
#print axioms XuGap.MagneticGrid.SignedCell.coarse_sum
#print axioms XuGap.MagneticGrid.SignedCell.linkPrice
#print axioms XuGap.MagneticGrid.SignedCell.link_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.coarse_bill
#print axioms XuGap.MagneticGrid.SignedCell.coarse_term_error
#print axioms XuGap.MagneticGrid.SignedCell.coarse_difference

/-!
# The actual complementary projector on the coarse lattice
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

open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
open XuGap.ActualNativeQColor (QColor QColor_summable)
open XuGap.ActualNativeBandSignConvolution
open XuGap.ActualMagneticTransportedConvolution (transportedKernel transportedKernel_term_norm)
open Matrix

open XuGap.ActualNativeBandOperatorMoments (operator_ext)
open XuGap.ActualNativeHaarConvolution (coeffCLM_apply)

theorem coeff_add (F G : Sym I J) (r : Index) :
    coeff (F+G) r = coeff F r + coeff G r := by
  ext i j : 1
  apply operator_ext
  intro μ ν
  simp only [Matrix.add_apply,map_add,coeff_entry,←coeffCLM_apply]

def coarseCost := nativeCost + (1/2:ℝ)*linkPrice*nativeMoment 1

theorem native_nonneg : 0 ≤ nativeCost :=
  mul_nonneg (mul_nonneg (by norm_num) (nativeMoment_nonneg _)) (loss_nonneg (by norm_num))

theorem coarse_nonneg : 0 ≤ coarseCost :=
  add_nonneg native_nonneg (mul_nonneg (mul_nonneg (by norm_num) link_nonneg) (nativeMoment_nonneg _))

variable [NeZero m] [NeZero L] (V : Links m L) (A : Config m) (k : ℕ)

theorem coarse_lift (h : Summable (fun r => atom V (anchor L) (anchor L) r (reduced k r))) :
    lift V (anchor L) (anchor L) (coeff (coarseBand k)) =
      (1/2:ℂ) • (1+lift V (anchor L) (anchor L) (reduced k)) := by
  have hs := ((one_sum V (anchor L)).add h.hasSum).const_smul (1/2:ℂ)
  unfold lift coarseBand
  refine (tsum_congr ?_).trans hs.tsum_eq
  intro r
  rw [coeff_smul,atom_smul,coeff_add,reduced_coeff,atom_add]

theorem anchor_weight (ha : 0 ≤ a) (hl : a*L ≤ nativeRate) (x y : Node m Unit) :
    weight m a (anchor L) (anchor L) x y ≤ fullWeight m (unroot m x) (unroot m y) := by
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left (anchor_distance x y) ha).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)

theorem coarse_error (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (hd : 0 ≤ δ) (h : Compatible V A δ) (hc : loops A δ) (hs : loss δ ≤ 1/2) :
    Both (weight m a (anchor L) (anchor L))
      (coarseEmpty V A k - lift V (anchor L) (anchor L) (coeff (coarseBand k))) (coarseCost*δ) := by
  obtain ⟨hr,he⟩ := coarse_difference V A k ha hl hd h
  have ho := ((occupied_error V.χ V.unit k A hd hc hs).relabel (unroot m)).weaken
    (anchor_weight ha hl)
  have hp := ho.neg.add (he.smul (1/2)) (fun _ _ => (Real.exp_pos _).le)
  let Z := (occupied V.χ V.unit k A).submatrix (unroot m) (unroot m)
  let Y := (charSignSource V.χ k A).submatrix (unroot m) (unroot m)
  let S := (1 : Matrix (FullIndex m) (FullIndex m) ℂ).submatrix (unroot m) (unroot m)
  let R := lift V (anchor L) (anchor L) (reduced k)
  have e : S = 1 := submatrix_one_equiv _
  change Both _ (-(Z-(1/2:ℂ) • (S-Y)) + (1/2:ℂ) • (Y-R)) _ at hp
  rw [coarse_lift V k hr]
  change Both _ (S - Z - (1/2:ℂ) • (1+R)) _
  rw [e] at hp ⊢
  convert hp using 1
  · module
  · norm_num [coarseCost]
    ring

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.coeff_add
#print axioms XuGap.MagneticGrid.SignedCell.coarseCost
#print axioms XuGap.MagneticGrid.SignedCell.native_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.coarse_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.coarse_lift
#print axioms XuGap.MagneticGrid.SignedCell.anchor_weight
#print axioms XuGap.MagneticGrid.SignedCell.coarse_error
