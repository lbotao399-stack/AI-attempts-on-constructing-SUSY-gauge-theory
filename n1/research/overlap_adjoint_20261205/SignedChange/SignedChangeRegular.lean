import SignedChangeContinuity
import SignedChangeLaw

/-!
# Regularity as a closed constraint with a strict neighborhood of the trivial field
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
open XuGap.ActualNativeFinitePath
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualU1AdjointAlgebraU01 (adjoint_one)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualNativeSpinColorLift (colorLift_one)
open XuGap.ActualNativeQColor (COp)
variable {n N : ℕ} [NeZero n] [NeZero m] [NeZero L]

theorem step_continuous (x : Site n) (s : Step) :
    Continuous (fun U : Config n => nativeStep U x s) :=
  colorLiftLM.continuous_of_finiteDimensional.comp (native_continuous x s)

theorem step_trivial (x : Site n) (s : Step) : nativeStep (1 : Config n) x s = 1 := by
  have he : MagneticGrid.carry (1 : Config n) ((neutralSite n).symm x) (turnStep s) = 1 := by
    simp [MagneticGrid.carry]
  rw [nativeStep,nativeU,he,adjoint_one,colorLift_one]

theorem path_continuous (x : Site n) (l : List Step) :
    Continuous (fun U : Config n => gridPath n (nativeStep U) x l) := by
  induction l generalizing x with
  | nil => exact continuous_const
  | cons s l ih =>
    simp only [gridPath]
    exact (step_continuous x s).mul (ih _)

theorem path_trivial (x : Site n) (l : List Step) : gridPath n (nativeStep (1 : Config n)) x l = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => rw [gridPath,step_trivial,ih,mul_one]

theorem loop_continuous (x : Site n) (s t : Step) :
    Continuous (fun U : Config n => ‖around U x s t - 1‖) :=
  ((path_continuous x _).sub continuous_const).norm

theorem loop_trivial (x : Site n) (s t : Step) :
    ‖around (1 : Config n) x s t - 1‖ = 0 := by rw [around,path_trivial,sub_self,norm_zero]

theorem mismatch_continuous (x : Site m) (s : Step) :
    Continuous (fun U : Config m × Config (m*L) =>
      ‖nativeStep U.1 x s - straight (m:=m) (L:=L) U.2 x s‖) :=
  (((step_continuous x s).comp continuous_fst).sub
    ((path_continuous (place (anchor L) x ()) (segment L s)).comp continuous_snd)).norm

theorem mismatch_trivial (x : Site m) (s : Step) :
    ‖nativeStep (1 : Config m) x s - straight (m:=m) (L:=L) 1 x s‖ = 0 := by
  rw [straight,step_trivial,path_trivial,sub_self,norm_zero]

theorem regular_closed (n : ℕ) [NeZero n] (δ : ℝ) : IsClosed {U : Config n | loops U δ} := by
  simp only [loops,Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_le (loop_continuous x s t) continuous_const

theorem regular_at_one (n : ℕ) [NeZero n] (hd : 0 < δ) :
    ∀ᶠ U : Config n in 𝓝 1, loops U δ := by
  unfold loops
  refine eventually_all.mpr fun x => eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
  exact (eventually_lt_nhds (show ‖around (1 : Config n) x s t - 1‖ < δ by
    rw [loop_trivial]; exact hd)).filter_mono (loop_continuous x s t).continuousAt |>.mono
    (fun _ h => h.le)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.step_continuous
#print axioms XuGap.MagneticGrid.SignedCell.step_trivial
#print axioms XuGap.MagneticGrid.SignedCell.path_continuous
#print axioms XuGap.MagneticGrid.SignedCell.path_trivial
#print axioms XuGap.MagneticGrid.SignedCell.loop_continuous
#print axioms XuGap.MagneticGrid.SignedCell.loop_trivial
#print axioms XuGap.MagneticGrid.SignedCell.mismatch_continuous
#print axioms XuGap.MagneticGrid.SignedCell.mismatch_trivial
#print axioms XuGap.MagneticGrid.SignedCell.regular_closed
#print axioms XuGap.MagneticGrid.SignedCell.regular_at_one

/-!
# A simultaneous cutoff for the fine and coarse variables
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
open XuGap.ActualNativeFinitePath
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualU1AdjointAlgebraU01 (adjoint_one)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualNativeSpinColorLift (colorLift_one)
open XuGap.ActualNativeQColor (COp)
variable {n N : ℕ} [NeZero n] [NeZero m] [NeZero L]

def regularBlock (m L : ℕ) [NeZero m] [NeZero L] (δ : ℝ) : Set (Config m × Config (m*L)) :=
  {U | loops U.1 δ ∧ loops U.2 δ ∧ ∀ x s,
    ‖nativeStep U.1 x s - straight (m:=m) (L:=L) U.2 x s‖ ≤ δ}

theorem regularBlock_closed (m L : ℕ) [NeZero m] [NeZero L] (δ : ℝ) :
    IsClosed (regularBlock m L δ) := by
  have h1 : IsClosed {U : Config m × Config (m*L) | loops U.1 δ} :=
    (regular_closed m δ).preimage (continuous_fst (Y:=Config (m*L)))
  have h2 : IsClosed {U : Config m × Config (m*L) | loops U.2 δ} :=
    (regular_closed (m*L) δ).preimage (continuous_snd (X:=Config m))
  have h3 : IsClosed {U : Config m × Config (m*L) | ∀ x s,
      ‖nativeStep U.1 x s - straight (m:=m) (L:=L) U.2 x s‖ ≤ δ} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun s =>
      isClosed_le (mismatch_continuous (m:=m) (L:=L) x s) continuous_const
  exact h1.inter (h2.inter h3)

theorem regularBlock_one (m L : ℕ) [NeZero m] [NeZero L] (hd : 0 < δ) :
    regularBlock m L δ ∈ 𝓝 1 := by
  have h1 : ∀ᶠ U : Config m × Config (m*L) in 𝓝 1, loops U.1 δ :=
    ((continuous_fst (X:=Config m) (Y:=Config (m*L))).tendsto 1).eventually (regular_at_one m hd)
  have h2 : ∀ᶠ U : Config m × Config (m*L) in 𝓝 1, loops U.2 δ :=
    ((continuous_snd (X:=Config m) (Y:=Config (m*L))).tendsto 1).eventually (regular_at_one (m*L) hd)
  have h3 : ∀ᶠ U : Config m × Config (m*L) in 𝓝 1, ∀ x s,
      ‖nativeStep U.1 x s - straight (m:=m) (L:=L) U.2 x s‖ ≤ δ := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun s => ?_
    have he : ‖nativeStep (1 : Config m) x s - straight (m:=m) (L:=L) 1 x s‖ < δ := by
      rw [mismatch_trivial]; exact hd
    exact ((eventually_lt_nhds he).filter_mono
      ((mismatch_continuous (m:=m) (L:=L) x s).tendsto 1)).mono (fun _ h => h.le)
  exact h1.and (h2.and h3)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.regularBlock
#print axioms XuGap.MagneticGrid.SignedCell.regularBlock_closed
#print axioms XuGap.MagneticGrid.SignedCell.regularBlock_one

/-!
# One common field at each adjacent pair of scales
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
open XuGap.ActualNativeFinitePath
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualU1AdjointAlgebraU01 (adjoint_one)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualNativeSpinColorLift (colorLift_one)
open XuGap.ActualNativeQColor (COp)
variable {n N : ℕ} [NeZero n] [NeZero m] [NeZero L]

def cellSide (m L : ℕ) : ℕ → ℕ
  | 0 => m
  | j+1 => cellSide m L j * L

omit [NeZero m] [NeZero L] in
theorem cellSide_eq (m L j : ℕ) : cellSide m L j = m*L^j := by
  induction j with
  | zero => simp [cellSide]
  | succ j ih => rw [cellSide,ih,pow_succ,mul_assoc]

theorem cellSide_ne (m L : ℕ) [NeZero m] [NeZero L] (j : ℕ) : NeZero (cellSide m L j) := by
  rw [cellSide_eq]
  infer_instance

attribute [local instance] cellSide_ne

abbrev commonFields (m L N : ℕ) := (j : Fin (N+1)) → Config (cellSide m L j.val)


def fieldPair (m L : ℕ) (j : Fin N) (U : commonFields m L N) :
    Config (cellSide m L j.val) × Config (cellSide m L j.val * L) := (U j.castSucc,U j.succ)

omit [NeZero m] [NeZero L] in
theorem fieldPair_continuous (m L : ℕ) (j : Fin N) : Continuous (fieldPair m L j) :=
  (continuous_apply (π:=fun i : Fin (N+1) => Config (cellSide m L i.val)) j.castSucc).prodMk
    (continuous_apply (π:=fun i : Fin (N+1) => Config (cellSide m L i.val)) j.succ)

def regularFields (m L N : ℕ) [NeZero m] [NeZero L] (δ : ℝ) : Set (commonFields m L N) :=
  ⋂ j : Fin N, (fieldPair m L j) ⁻¹' regularBlock (cellSide m L j.val) L δ

theorem regularFields_closed (m L N : ℕ) [NeZero m] [NeZero L] (δ : ℝ) :
    IsClosed (regularFields m L N δ) :=
  isClosed_iInter fun j => (regularBlock_closed (cellSide m L j.val) L δ).preimage
    (fieldPair_continuous m L j)

theorem regularFields_one (m L N : ℕ) [NeZero m] [NeZero L] (hd : 0 < δ) :
    regularFields m L N δ ∈ 𝓝 (1 : commonFields m L N) :=
  Filter.iInter_mem.mpr fun j => (fieldPair_continuous m L j).continuousAt.preimage_mem_nhds
    (regularBlock_one (cellSide m L j.val) L hd)

theorem regularFields_pair (U : regularFields m L N δ) (j : Fin N) :
    fieldPair m L j U.val ∈ regularBlock (cellSide m L j.val) L δ :=
  Set.mem_iInter.mp U.property j

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.cellSide
#print axioms XuGap.MagneticGrid.SignedCell.cellSide_eq
#print axioms XuGap.MagneticGrid.SignedCell.cellSide_ne
#print axioms XuGap.MagneticGrid.SignedCell.commonFields
#print axioms XuGap.MagneticGrid.SignedCell.fieldPair
#print axioms XuGap.MagneticGrid.SignedCell.fieldPair_continuous
#print axioms XuGap.MagneticGrid.SignedCell.regularFields
#print axioms XuGap.MagneticGrid.SignedCell.regularFields_closed
#print axioms XuGap.MagneticGrid.SignedCell.regularFields_one
#print axioms XuGap.MagneticGrid.SignedCell.regularFields_pair

/-!
# Positive product Haar mass on the simultaneous regular history
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open MeasureTheory Filter Topology
open XuGap.ActualNativeFinitePath
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualU1AdjointAlgebraU01 (adjoint_one)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualNativeSpinColorLift (colorLift_one)
open XuGap.ActualNativeQColor (COp)
variable {n N : ℕ} [NeZero n] [NeZero m] [NeZero L]
attribute [local instance] cellSide_ne

def fieldHaar (m L N : ℕ) : Measure (commonFields m L N) :=
  Measure.pi fun j : Fin (N+1) => linkMeasure (cellSide m L j.val)

omit [NeZero m] [NeZero L] in
theorem fieldHaar_probability (m L N : ℕ) : IsProbabilityMeasure (fieldHaar m L N) := by
  constructor
  simp only [fieldHaar,linkMeasure,gaugeHaar,Measure.pi_univ,XuGap.ActualSU2HaarU01.haar_univ,
    Finset.prod_const_one]

omit [NeZero m] [NeZero L] in
theorem fieldHaar_open (m L N : ℕ) : Measure.IsOpenPosMeasure (fieldHaar m L N) := by
  unfold fieldHaar linkMeasure gaugeHaar XuGap.ActualSU2HaarU01.haar
  infer_instance

attribute [local instance] fieldHaar_probability fieldHaar_open

def regularHaar (m L N : ℕ) [NeZero m] [NeZero L] (δ : ℝ) : Measure (regularFields m L N δ) :=
  (fieldHaar m L N).comap Subtype.val

theorem regularHaar_mass (m L N : ℕ) [NeZero m] [NeZero L] (δ : ℝ) :
    regularHaar m L N δ Set.univ = fieldHaar m L N (regularFields m L N δ) := by
  rw [regularHaar,comap_subtype_coe_apply (regularFields_closed _ _ _ _).measurableSet]
  simp

theorem regularHaar_positive (m L N : ℕ) [NeZero m] [NeZero L] (hd : 0 < δ) :
    0 < regularHaar m L N δ Set.univ := by
  rw [regularHaar_mass]
  exact Measure.measure_pos_of_mem_nhds _ (regularFields_one m L N hd)

theorem regularHaar_finite (m L N : ℕ) [NeZero m] [NeZero L] (δ : ℝ) :
    IsFiniteMeasure (regularHaar m L N δ) :=
  ⟨by rw [regularHaar_mass]; exact measure_lt_top _ _⟩

theorem regular_compact (m L N : ℕ) [NeZero m] [NeZero L] (δ : ℝ) :
    CompactSpace (regularFields m L N δ) :=
  isCompact_iff_compactSpace.mp (regularFields_closed _ _ _ _).isCompact

attribute [local instance] regularHaar_finite regular_compact

theorem regular_integrable {X : regularFields m L N δ → ℝ} (hx : Continuous X) :
    Integrable X (regularHaar m L N δ) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hx.continuousOn
  exact (integrable_const C).mono' hx.aestronglyMeasurable
    (Eventually.of_forall fun t => hC t (Set.mem_univ t))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.fieldHaar
#print axioms XuGap.MagneticGrid.SignedCell.fieldHaar_probability
#print axioms XuGap.MagneticGrid.SignedCell.fieldHaar_open
#print axioms XuGap.MagneticGrid.SignedCell.regularHaar
#print axioms XuGap.MagneticGrid.SignedCell.regularHaar_mass
#print axioms XuGap.MagneticGrid.SignedCell.regularHaar_positive
#print axioms XuGap.MagneticGrid.SignedCell.regularHaar_finite
#print axioms XuGap.MagneticGrid.SignedCell.regular_compact
#print axioms XuGap.MagneticGrid.SignedCell.regular_integrable
