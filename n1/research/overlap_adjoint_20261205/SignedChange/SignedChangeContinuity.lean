import SignedChangeSpin

/-!
# Continuity in the actual link variables, including all winding paths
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

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeQColor (COp QColor QColor_summable)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeAxisOrder
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
variable {n : ℕ} [NeZero n]

open XuGap.ActualNativeSpectralProjection
variable {f : Site n → ℝ} {A A' : Config n} {k : ℕ} {χ χ' : Fin 4 → ℂ}
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 fundamental traceReal adjColor)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualMagneticTransportedConvolution (transportedKernel transportedKernel_term_norm)
variable {Ω : Type} [TopologicalSpace Ω]

theorem adjoint_continuous : Continuous adMatrix := by
  have hc : Continuous (fun x : SU2 => fundamental x) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply continuous_matrix
  intro i j
  unfold adMatrix adjColor traceReal
  apply Complex.continuous_ofReal.comp
  apply continuous_const.mul
  apply Complex.continuous_re.comp
  exact (((continuous_const.matrix_mul hc).matrix_mul continuous_const).matrix_mul
    hc.matrix_conjTranspose).matrix_trace

theorem native_continuous (x : Site n) (s : Step) : Continuous (fun U : Config n => nativeU U x s) := by
  apply adjoint_continuous.comp
  change Continuous (fun U : Config n => MagneticGrid.carry U ((neutralSite n).symm x) (turnStep s))
  unfold MagneticGrid.carry
  split
  · exact continuous_apply _
  · exact (continuous_apply _).inv

theorem signed_path_continuous (χ : Fin 4 → ℂ) (x : Site n) (l : List Step) :
    Continuous (fun U : Config n => matrixGridPath n (charU χ (nativeU U)) x l) := by
  induction l generalizing x with
  | nil => exact continuous_const
  | cons s l ih =>
    simp only [matrixGridPath]
    exact (continuous_const.smul (native_continuous x s)).matrix_mul (ih _)

theorem signed_order_continuous (χ : Fin 4 → ℂ) (x : Site n) (r : Index) :
    Continuous (fun U : Config n => physicalOrderTransport n (charU χ (nativeU U)) x r) := by
  simp_rw [physicalOrderTransport_color,←colorLiftLM_apply]
  apply colorLiftLM.continuous_of_finiteDimensional.comp
  unfold matrixOrderTransport
  exact continuous_const.smul (continuous_finset_sum _ fun _ _ => signed_path_continuous χ x _)

theorem signed_kernel_continuous (hχ : ∀ i, ‖χ i‖ = 1) (k : ℕ) (x y : Site n) :
    Continuous (fun U : Config n => physicalSignKernel n k (charU χ (nativeU U)) x y) := by
  unfold physicalSignKernel transportedKernel
  refine continuous_tsum ?_ (QColor_summable k) ?_
  · intro r
    by_cases h : torusShift n x r = y
    · simp only [h,if_true]
      exact continuous_const.mul (signed_order_continuous χ x r)
    · simp only [h,if_false]
      exact continuous_const
  · intro r U
    exact transportedKernel_term_norm (torusShift n) _ (QColor k)
      (physicalOrderTransport_norm n _ (charU_norm χ hχ _ (native_norm U))) x y r

theorem signed_source_continuous (hχ : ∀ i, ‖χ i‖ = 1) (k : ℕ) :
    Continuous (fun U : Config n => charSignSource χ k U) := by
  apply continuous_matrix
  intro i j
  exact (spinRead i.2 j.2).continuous.comp (signed_kernel_continuous hχ k i.1 j.1)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.adjoint_continuous
#print axioms XuGap.MagneticGrid.SignedCell.native_continuous
#print axioms XuGap.MagneticGrid.SignedCell.signed_path_continuous
#print axioms XuGap.MagneticGrid.SignedCell.signed_order_continuous
#print axioms XuGap.MagneticGrid.SignedCell.signed_kernel_continuous
#print axioms XuGap.MagneticGrid.SignedCell.signed_source_continuous

/-!
# A continuous occupied projection on every regular parameter space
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

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeQColor (COp QColor QColor_summable)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeAxisOrder
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
variable {n : ℕ} [NeZero n]

open XuGap.ActualNativeSpectralProjection
variable {f : Site n → ℝ} {A A' : Config n} {k : ℕ} {χ χ' : Fin 4 → ℂ}
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 fundamental traceReal adjColor)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualMagneticTransportedConvolution (transportedKernel transportedKernel_term_norm)
variable {Ω : Type} [TopologicalSpace Ω]

open XuGap.ActualMagneticGraphSeries XuGap.ActualMagneticWeightedSign
open XuGap.ActualMagneticSignMatrix

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem sign_series_continuous [Fintype I] [DecidableEq I]
    {w : I → I → ℝ} {X : Ω → Matrix I I ℂ} (hw : StepWeight w)
    (hc : Continuous X) (hx : ∀ t, Both w (X t) (1/2)) :
    Continuous (fun t => 1+weightedSignTail (X t)) := by
  have he (t : Ω) : 1+weightedSignTail (X t) =
      ∑' k : ℕ, (signCoeff k:ℂ) • (X t)^k := (half_summation hw (hx t)).1.tsum_eq.symm
  simp_rw [he]
  refine continuous_tsum ?_ (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num)
    (by norm_num)).summable ?_
  · intro k
    exact continuous_const.smul (hc.pow k)
  · intro k t
    apply Both.norm_le _ hw.ge (by positivity)
    refine (((hx t).half_pow hw k).smul _).mono ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) (signCoeff_abs_le k)

theorem occupied_continuous {U : Ω → Config n} (hc : Continuous U)
    (hχ : ∀ i, ‖χ i‖ = 1) (k : ℕ) (hd : 0 ≤ δ) (hU : ∀ t, loops (U t) δ)
    (hs : loss δ ≤ 1/2) : Continuous (fun t => occupied χ hχ k (U t)) := by
  let X := fun t => charSignSource χ k (U t)
  have h1 : Continuous X := (signed_source_continuous hχ k).comp hc
  have h2 : ∀ t, Both (fullWeight n) (X t*X t-1) (1/2) :=
    fun t => Both.mono (char_weighted_defect χ hχ k _ δ hd (hU t)) hs
  have h3 := sign_series_continuous (full_step n) ((h1.matrix_mul h1).sub continuous_const) h2
  have he (t : Ω) : occupied χ hχ k (U t) = 1-(1/2:ℂ) •
      (1+X t*(1+weightedSignTail (X t*X t-1))) := by
    rw [occupied,positiveProjection,half_formula (full_step n) _ (h2 t)]
  simp_rw [he]
  exact continuous_const.sub (continuous_const.smul (continuous_const.add (h1.matrix_mul h3)))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.sign_series_continuous
#print axioms XuGap.MagneticGrid.SignedCell.occupied_continuous

/-!
# Continuity of the native smooth transfer and both projections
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

open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeQColor (COp QColor QColor_summable)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeAxisOrder
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
variable {n : ℕ} [NeZero n]

open XuGap.ActualNativeSpectralProjection
variable {f : Site n → ℝ} {A A' : Config n} {k : ℕ} {χ χ' : Fin 4 → ℂ}
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 fundamental traceReal adjColor)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualMagneticTransportedConvolution (transportedKernel transportedKernel_term_norm)
variable {Ω : Type} [TopologicalSpace Ω]
variable [NeZero m] [NeZero L]
variable {U : Ω → Config (m*L)} {B : Ω → Config m}
variable {z : Ω → ℂ}
variable {C : Ω → Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}

omit [NeZero m] in
theorem quad_continuous
    {D : Ω → Matrix (Node m I) (Node m I) ℂ} {E : Ω → Matrix (Node m I) (Node m J) ℂ}
    {F : Ω → Matrix (Node m J) (Node m I) ℂ} {G : Ω → Matrix (Node m J) (Node m J) ℂ}
    (hd : Continuous D) (he : Continuous E) (hf : Continuous F) (hg : Continuous G) :
    Continuous (fun t => quad (D t) (E t) (F t) (G t)) :=
  (hd.matrix_fromBlocks he hf hg).matrix_submatrix _ _

theorem pair_continuous (hu : Continuous U) (hb : Continuous B)
    (hχ : ∀ i, ‖χ i‖ = 1) (k l : ℕ) (hd : 0 ≤ δ)
    (hU : ∀ t, loops (U t) δ) (hB : ∀ t, loops (B t) δ) (hs : loss δ ≤ 1/2) :
    Continuous (fun t => pairProjection ⟨U t,χ,hχ⟩ (B t) k l) :=
  quad_continuous ((occupied_continuous hu hχ k hd hU hs).matrix_submatrix (regrid m L) (regrid m L))
    continuous_const continuous_const
    ((continuous_const.sub (occupied_continuous hb hχ l hd hB hs)).matrix_submatrix
      (unroot m) (unroot m))

theorem smoothTerm_continuous (hχ : ∀ i, ‖χ i‖ = 1) (r : Index) :
    Continuous (fun A : Config (m*L) => smoothTerm (m:=m) (L:=L) ⟨A,χ,hχ⟩ r) := by
  apply continuous_matrix
  intro x y
  by_cases he : y.1 = torusShift m x.1 r
  · simp only [smoothTerm,block,he,if_true,travel]
    exact (spinRead x.2.2 y.2.2).continuous.comp (continuous_const.smul
      (signed_order_continuous χ (place (anchor L) x.1 x.2.1) (jump (anchor L) (digits L) x.2.1 y.2.1 r)))
  · simp only [smoothTerm,block,he,if_false]
    exact continuous_const

theorem smoothColumn_continuous (hχ : ∀ i, ‖χ i‖ = 1) :
    Continuous (fun A : Config (m*L) => smoothColumn (m:=m) (L:=L) ⟨A,χ,hχ⟩) := by
  simp_rw [smooth_sum]
  exact continuous_finset_sum _ (fun _ _ => smoothTerm_continuous hχ _)

theorem transfer_continuous (hu : Continuous U) (hz : Continuous z) (hc : Continuous C)
    (hχ : ∀ i, ‖χ i‖ = 1) :
    Continuous (fun t => transfer (z t • smoothColumn (m:=m) (L:=L) ⟨U t,χ,hχ⟩) (C t)) := by
  have hs := hz.smul ((smoothColumn_continuous (m:=m) (L:=L) hχ).comp hu)
  exact continuous_const.matrix_mul (quad_continuous (continuous_const.add hc)
    hs.matrix_conjTranspose (hs.matrix_mul (continuous_const.add hc)) continuous_const)

theorem occupiedRoot_continuous (hu : Continuous U) (hb : Continuous B)
    (hz : Continuous z) (hc : Continuous C) (hχ : ∀ i, ‖χ i‖ = 1) (k l : ℕ) (hd : 0 ≤ δ)
    (hU : ∀ t, loops (U t) δ) (hB : ∀ t, loops (B t) δ) (hs : loss δ ≤ 1/2) :
    Continuous (fun t => occupiedRoot ⟨U t,χ,hχ⟩ (B t) k l (z t) (C t)) := by
  have hw := (transfer_continuous hu hz hc hχ).matrix_mul (pair_continuous hu hb hχ k l hd hU hB hs)
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp ((((hw.matrix_mul
    hw.matrix_conjTranspose).add continuous_const).sub continuous_const).matrix_det))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.quad_continuous
#print axioms XuGap.MagneticGrid.SignedCell.pair_continuous
#print axioms XuGap.MagneticGrid.SignedCell.smoothTerm_continuous
#print axioms XuGap.MagneticGrid.SignedCell.smoothColumn_continuous
#print axioms XuGap.MagneticGrid.SignedCell.transfer_continuous
#print axioms XuGap.MagneticGrid.SignedCell.occupiedRoot_continuous
