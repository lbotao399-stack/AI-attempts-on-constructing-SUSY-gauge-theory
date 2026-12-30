import SignedChangeSign

/-!
# Conjugation by site phases in the original site order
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

variable {u : I → ℂ} {v : J → ℂ} {s : K → ℂ}
variable {X Y : Matrix I J ℂ} {Z : Matrix J K ℂ}

def turn (u : I → ℂ) (v : J → ℂ) (X : Matrix I J ℂ) : Matrix I J ℂ :=
  Matrix.of fun i j => (u i * star (v j)) * X i j

theorem phase_unit {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  norm_num

theorem turn_diag (hu : ∀ i, ‖u i‖ = 1) (A : Matrix I I ℂ) (i : I) :
    turn u u A i i = A i i := by simp only [turn,Matrix.of_apply,phase_unit (hu _),one_mul]

theorem turn_one [DecidableEq I] (hu : ∀ i, ‖u i‖ = 1) :
    turn u u 1 = 1 := by
  ext i j
  by_cases h : i=j
  · subst j; exact turn_diag hu _ i
  · simp [turn,Matrix.one_apply,h]

theorem turn_zero (u : I → ℂ) (v : J → ℂ) : turn u v 0 = 0 := by ext; simp [turn]

theorem turn_add (u : I → ℂ) (v : J → ℂ) (X Y : Matrix I J ℂ) :
    turn u v (X+Y) = turn u v X + turn u v Y := by ext; simp [turn,mul_add]

theorem turn_sub (u : I → ℂ) (v : J → ℂ) (X Y : Matrix I J ℂ) :
    turn u v (X-Y) = turn u v X - turn u v Y := by ext; simp [turn,mul_sub]

theorem turn_smul (u : I → ℂ) (v : J → ℂ) (z : ℂ) (X : Matrix I J ℂ) :
    turn u v (z • X) = z • turn u v X := by
  ext
  simp only [turn,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem turn_adj (u : I → ℂ) (v : J → ℂ) (X : Matrix I J ℂ) :
    turn v u Xᴴ = (turn u v X)ᴴ := by
  ext
  simp only [turn,Matrix.of_apply,Matrix.conjTranspose_apply,StarMul.star_mul,star_star]
  ring

theorem turn_mul [Fintype J] (u : I → ℂ) (s : K → ℂ) (hv : ∀ j, ‖v j‖ = 1)
    (X : Matrix I J ℂ) (Z : Matrix J K ℂ) :
    turn u s (X*Z) = turn u v X * turn v s Z := by
  ext i k
  simp only [turn,Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = (v j * star (v j)) * (u i * star (s k) * (X i j * Z j k)) := by rw [phase_unit (hv j),one_mul]
    _ = _ := by ring

theorem turn_norm (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (X : Matrix I J ℂ) (i : I) (j : J) : ‖turn u v X i j‖ = ‖X i j‖ := by
  simp only [turn,Matrix.of_apply,norm_mul,norm_star,hu,hv,one_mul]

theorem Both.turn [Fintype I] [Fintype J] {w : I → J → ℝ} {C : ℝ}
    (h : Both w X C) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    Both w (SignedCell.turn u v X) C := by simpa only [Both,turn_norm hu hv] using h

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.turn
#print axioms XuGap.MagneticGrid.SignedCell.phase_unit
#print axioms XuGap.MagneticGrid.SignedCell.turn_diag
#print axioms XuGap.MagneticGrid.SignedCell.turn_one
#print axioms XuGap.MagneticGrid.SignedCell.turn_zero
#print axioms XuGap.MagneticGrid.SignedCell.turn_add
#print axioms XuGap.MagneticGrid.SignedCell.turn_sub
#print axioms XuGap.MagneticGrid.SignedCell.turn_smul
#print axioms XuGap.MagneticGrid.SignedCell.turn_adj
#print axioms XuGap.MagneticGrid.SignedCell.turn_mul
#print axioms XuGap.MagneticGrid.SignedCell.turn_norm
#print axioms XuGap.MagneticGrid.SignedCell.Both.turn

/-!
# Covariance of the actual sign series through both complements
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

open XuGap.ActualMagneticGraphSeries
open XuGap.ActualMagneticWeightedSign
open XuGap.ActualMagneticSignMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualStationaryWeightedGramSeries948
variable [Fintype I] [DecidableEq I] {w : I → I → ℝ} {u : I → ℝ}
variable {X Y : Matrix I I ℂ} {A C : ℝ}

variable {u₀ : I → ℂ}
omit [Fintype I] [DecidableEq I] in
theorem turn_hermitian (u₀ : I → ℂ) (hx : X.IsHermitian) :
    (turn u₀ u₀ X).IsHermitian := by
  change (turn u₀ u₀ X)ᴴ = turn u₀ u₀ X
  rw [←turn_adj,hx.eq]

theorem turn_defect (hu : ∀ i, ‖u₀ i‖ = 1) (X : Matrix I I ℂ) :
    turn u₀ u₀ (X*X-1) = turn u₀ u₀ X * turn u₀ u₀ X - 1 := by
  rw [turn_sub,turn_one hu,turn_mul _ _ hu]

theorem turn_power (hu : ∀ i, ‖u₀ i‖ = 1) (X : Matrix I I ℂ) (n : ℕ) :
    turn u₀ u₀ (X^n) = (turn u₀ u₀ X)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,turn_one hu]
  | succ n ih => rw [pow_succ,pow_succ,turn_mul _ _ hu,ih]

theorem turn_tail (hu : ∀ i, ‖u₀ i‖ = 1) (X : Matrix I I ℂ) :
    turn u₀ u₀ (weightedSignTail X) = weightedSignTail (turn u₀ u₀ X) := by
  ext i j
  change (u₀ i * star (u₀ j)) * (∑' k : ℕ, (signCoeff (k+1):ℂ)*(X^(k+1)) i j) =
    ∑' k : ℕ, (signCoeff (k+1):ℂ)*((turn u₀ u₀ X)^(k+1)) i j
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [←turn_power hu]
  simp only [turn,Matrix.of_apply]
  ring

theorem turn_occupied (hw : StepWeight w) (hu : ∀ i, ‖u₀ i‖ = 1) (hx : X.IsHermitian)
    (h : Both w (X*X-1) (1/2)) :
    turn u₀ u₀ (1-positiveProjection X hx) =
      1-positiveProjection (turn u₀ u₀ X) (turn_hermitian u₀ hx) := by
  have he := h.turn hu hu
  rw [turn_defect hu] at he
  unfold positiveProjection
  rw [turn_sub,turn_one hu,turn_smul,turn_add,turn_one hu,half_formula hw hx h,
    half_formula hw _ he,turn_mul _ _ hu,turn_add,turn_one hu,turn_tail hu,turn_defect hu]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.turn_hermitian
#print axioms XuGap.MagneticGrid.SignedCell.turn_defect
#print axioms XuGap.MagneticGrid.SignedCell.turn_power
#print axioms XuGap.MagneticGrid.SignedCell.turn_tail
#print axioms XuGap.MagneticGrid.SignedCell.turn_occupied

/-!
# Moving the spin seam along the actual directed edges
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

variable {u : Site n → ℂ} (U : Site n → Step → ColorMat)

def face (u : Site n → ℂ) (U : Site n → Step → ColorMat) (x : Site n) (i : Step) :=
  (u x * star (u (torusShift n x (stepVector i)))) • U x i

omit [NeZero n] in
theorem face_norm (hu : ∀ x, ‖u x‖ = 1) (h : ∀ x i, ‖(colorLift (U x i):COp)‖ ≤ 1)
    (x : Site n) (i : Step) : ‖(colorLift (face u U x i):COp)‖ ≤ 1 := by
  unfold face
  rw [←colorLiftLM_apply,map_smul,colorLiftLM_apply,
    phase_op_norm _ (by simp only [norm_mul,norm_star,hu,one_mul])]
  exact h _ _

omit [NeZero n] in
theorem face_path (hu : ∀ x, ‖u x‖ = 1) (x : Site n) (l : List Step) :
    matrixGridPath n (face u U) x l =
      (u x * star (u (torusShift n x (displacement stepVector l)))) • matrixGridPath n U x l := by
  induction l generalizing x with
  | nil => simp only [matrixGridPath,displacement,List.map_nil,List.sum_nil,torusShift_zero,phase_unit (hu x),one_smul]
  | cons i l ih =>
    rw [matrixGridPath,matrixGridPath,face,ih,smul_mul_smul_comm,
      show displacement stepVector (i::l)=stepVector i + displacement stepVector l
        by simp [displacement],←torusShift_add]
    congr 1
    set y := torusShift n x (stepVector i)
    rw [←mul_assoc,mul_assoc (u x),mul_comm (star (u y)) (u y),phase_unit (hu y),mul_one]

omit [NeZero n] in
theorem face_travel (hu : ∀ x, ‖u x‖ = 1) (x : Site n) (r : Index) :
    physicalOrderTransport n (face u U) x r =
      (u x * star (u (torusShift n x r))) • physicalOrderTransport n U x r := by
  rw [physicalOrderTransport_color,physicalOrderTransport_color]
  unfold matrixOrderTransport
  simp_rw [face_path U hu,orderWord_displacement,←Finset.smul_sum]
  rw [smul_comm]
  exact colorLiftLM.map_smul _ _

theorem face_kernel (hu : ∀ x, ‖u x‖ = 1) (k : ℕ) (x y : Site n) :
    physicalSignKernel n k (face u U) x y =
      (u x * star (u y)) • physicalSignKernel n k U x y := by
  unfold physicalSignKernel XuGap.ActualMagneticTransportedConvolution.transportedKernel
  rw [←tsum_const_smul'']
  apply tsum_congr
  intro r
  by_cases h : torusShift n x r=y
  · rw [if_pos h,if_pos h,face_travel U hu,h,mul_smul_comm]
  · simp [h]

def turnSite (u : Site n → ℂ) (i : FullIndex n) := u i.1

theorem face_sign (hu : ∀ x, ‖u x‖ = 1) (k : ℕ) :
    actualSignMatrix n k (face u U) =
      turn (turnSite u) (turnSite u) (actualSignMatrix n k U) := by
  ext i j
  unfold actualSignMatrix XuGap.ActualNativePhysicalSignMatrix.flatten
  rw [face_kernel U hu]
  exact (spinRead i.2 j.2).map_smul _ _

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.face
#print axioms XuGap.MagneticGrid.SignedCell.face_norm
#print axioms XuGap.MagneticGrid.SignedCell.face_path
#print axioms XuGap.MagneticGrid.SignedCell.face_travel
#print axioms XuGap.MagneticGrid.SignedCell.face_kernel
#print axioms XuGap.MagneticGrid.SignedCell.turnSite
#print axioms XuGap.MagneticGrid.SignedCell.face_sign

/-!
# The rooted scalar is invariant under a change of spin frame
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


variable [Fintype I] [DecidableEq I] {u : I → ℂ} {X : Matrix I I ℂ} {t : ℝ}

theorem turn_positive (u : I → ℂ) (hx : X.PosSemidef) : (turn u u X).PosSemidef := by
  have he : turn u u X = Matrix.diagonal u * X * (Matrix.diagonal u)ᴴ := by
    ext i j
    rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul]
    simp only [turn,Matrix.of_apply,Pi.star_apply]
    ring
  rw [he]
  exact hx.mul_mul_conjTranspose_same _

theorem turn_inverse (hu : ∀ i, ‖u i‖ = 1) (hx : IsUnit X) :
    IsUnit (turn u u X) ∧ Ring.inverse (turn u u X) = turn u u (Ring.inverse X) := by
  apply inverse_from_right
  rw [←turn_mul u u hu,Ring.mul_inverse_cancel _ hx,turn_one hu]

omit [Fintype I] in
theorem turn_segment (hu : ∀ i, ‖u i‖ = 1) (X : Matrix I I ℂ) (t : ℝ) :
    gramSegment t (turn u u X) = turn u u (gramSegment t X) := by
  rw [gramSegment,gramSegment,turn_add,turn_smul,turn_smul,turn_one hu]

theorem turn_ray (hu : ∀ i, ‖u i‖ = 1) (hx : IsUnit (gramSegment t X)) :
    rayOperator (turn u u X) t = turn u u (rayOperator X t) := by
  rw [rayOperator,rayOperator,turn_segment hu,(turn_inverse hu hx).2,
    turn_mul _ _ hu,turn_sub,turn_one hu]

theorem turn_read (hu : ∀ i, ‖u i‖ = 1) (hx : X.PosSemidef) (hux : IsUnit X) (i : I) :
    gramLog (turn u u X) i i = gramLog X i i := by
  simp only [gramLog,Matrix.of_apply]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  dsimp only
  rw [turn_ray hu (gram_segment_inverse hx hux ht).1,turn_diag hu]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.turn_positive
#print axioms XuGap.MagneticGrid.SignedCell.turn_inverse
#print axioms XuGap.MagneticGrid.SignedCell.turn_segment
#print axioms XuGap.MagneticGrid.SignedCell.turn_ray
#print axioms XuGap.MagneticGrid.SignedCell.turn_read

/-!
# The occupied projector with arbitrary unitary deck characters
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

variable {u : Site n → ℂ}

def projectionChange := (1+4*(12*nativeMoment 0)^2)*(2*(12*nativeMoment 0))

theorem projectionChange_nonneg : 0 ≤ projectionChange := by
  have h := nativeMoment_nonneg 0
  unfold projectionChange
  positivity

theorem signed_occupied_change
    (hχ : ∀ i, ‖χ i‖ = 1) (hχ' : ∀ i, ‖χ' i‖ = 1) (k : ℕ)
    (hf : Height n a f) (ha : 0 ≤ a) (ha' : a ≤ nativeRate)
    (hu : ∀ x, ‖u x‖ = 1)
    (h : Agrees a f (face u (charU χ (nativeU A))) (charU χ' (nativeU A')))
    (hd : 0 ≤ δ) (hA : loops A δ) (hA' : loops A' δ) (hs : loss δ ≤ 1/2) :
    Both (legWeight (legSite f) (legSite f))
      (turn (turnSite u) (turnSite u) (occupied χ hχ k A) - occupied χ' hχ' k A')
      projectionChange := by
  have h0 := nativeMoment_nonneg 0
  have h1 : ∀ i, ‖turnSite u i‖ = 1 := fun i => hu i.1
  have hU := charU_norm χ hχ _ (native_norm A)
  have hV := charU_norm χ' hχ' _ (native_norm A')
  have hx := char_hermitian χ hχ k A
  have hy := char_hermitian χ' hχ' k A'
  have hE : Both (fullWeight n) (charSignSource χ k A * charSignSource χ k A - 1) (loss δ) :=
    char_weighted_defect χ hχ k A δ hd hA
  have hE' : Both (fullWeight n) (charSignSource χ' k A' * charSignSource χ' k A' - 1) (loss δ) :=
    char_weighted_defect χ' hχ' k A' δ hd hA'
  have he := (hE.mono hs).turn h1 h1
  rw [turn_defect h1] at he
  have hHerm : (actualSignMatrix n k (face u (charU χ (nativeU A))) -
      actualSignMatrix n k (charU χ' (nativeU A'))).IsHermitian := by
    rw [face_sign _ hu]
    exact (turn_hermitian (turnSite u) hx).sub hy
  have diff := char_full_change k hf ha ha' h (face_norm _ hu hU) hV hHerm
  rw [face_sign _ hu] at diff
  unfold occupied
  rw [turn_occupied (full_step n) h1 hx (hE.mono hs)]
  exact half_projector_change (full_step n) (hf.native ha') hf.large
    (turn_hermitian (turnSite u) hx) hy (by positivity) (by positivity)
    ((char_full_bound hχ k A).turn h1 h1) (char_full_bound hχ' k A') he (hE'.mono hs) diff

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.projectionChange
#print axioms XuGap.MagneticGrid.SignedCell.projectionChange_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.signed_occupied_change
