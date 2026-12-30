import SignedChangeLog

/-!
# Actual powers of the two defects and the summable change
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

structure StepWeight {I : Type} (w : I → I → ℝ) : Prop where
  ge : ∀ i j, 1 ≤ w i j
  diag : ∀ i, w i i = 1
  tri : ∀ i j k, w i k ≤ w i j * w j k

omit [Fintype I] [DecidableEq I] in
theorem StepWeight.pos (h : StepWeight w) : ∀ i j, 0 ≤ w i j :=
  fun i j => zero_le_one.trans (h.ge i j)

theorem Both.half_pow (h : Both w X (1/2)) (hw : StepWeight w) (n : ℕ) :
    Both w (X^n) ((1/2)^n) :=
  power_bound w hw.pos hw.diag hw.tri X (1/2) (by norm_num) h.square n

theorem half_change_pow (hw : StepWeight w) (hu : Legs w u u)
    (hx : Both w X (1/2)) (hy : Both w Y (1/2)) (hc : 0 ≤ C)
    (h : Both (legWeight u u) (X-Y) C) (n : ℕ) :
    Both (legWeight u u) (X^n-Y^n) (2*C*((n:ℝ)*(1/2)^n)) := by
  induction n with
  | zero => simp [Both]
  | succ n ih =>
    rw [pow_succ',pow_succ']
    apply (hx.change_mul (hy.half_pow hw n) h ih hu hu (by norm_num) (by positivity) hc
      (by positivity)).mono
    rw [Nat.cast_succ,pow_succ]
    exact le_of_eq (by ring)

theorem half_change_series (C : ℝ) :
    HasSum (fun n : ℕ => 2*C*((n:ℝ)*(1/2)^n)) (4*C) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r:=(1/2:ℝ)) (by norm_num)
  convert h.mul_left (2*C) using 1
  ring

theorem half_summation (hw : StepWeight w) (hx : Both w X (1/2)) :
    HasSum (fun n : ℕ => (signCoeff n:ℂ) • (X^n)) (1+weightedSignTail X) ∧
    Both w (1+weightedSignTail X) 2 := by
  have h0 := hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
  have h1 (n : ℕ) : Both w ((signCoeff n:ℂ) • X^n) ((1/2:ℝ)^n) := by
    refine ((hx.half_pow hw n).smul _).mono ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) (signCoeff_abs_le n)
  obtain ⟨hs,hb⟩ := Both.series hw.ge (fun n => by positivity) h0.summable h1
  have he : (∑' n : ℕ, (signCoeff n:ℂ) • X^n) = 1+weightedSignTail X := by
    ext i j
    rw [matrix_sign_full_eq X (1/2) (by norm_num) (by norm_num)
      (fun i => (Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _)
        (hw.ge i j)).trans (hx.1 i))]
    exact (hs.hasSum.map (Matrix.entryAddMonoidHom ℂ i j)
      (continuous_id.matrix_elem i j)).tsum_eq.symm
  rw [he,h0.tsum_eq] at hb
  exact ⟨he ▸ hs.hasSum,hb.mono (by norm_num)⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.StepWeight
#print axioms XuGap.MagneticGrid.SignedCell.StepWeight.pos
#print axioms XuGap.MagneticGrid.SignedCell.Both.half_pow
#print axioms XuGap.MagneticGrid.SignedCell.half_change_pow
#print axioms XuGap.MagneticGrid.SignedCell.half_change_series
#print axioms XuGap.MagneticGrid.SignedCell.half_summation

/-!
# Weighted difference of the two exact occupied spectral projections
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

theorem half_series_difference (hw : StepWeight w) (hu : Legs w u u) (hu1 : ∀ i, 1 ≤ u i)
    (hx : Both w X (1/2)) (hy : Both w Y (1/2)) (hc : 0 ≤ C)
    (h : Both (legWeight u u) (X-Y) C) :
    Both (legWeight u u) ((1+weightedSignTail X)-(1+weightedSignTail Y)) (4*C) := by
  have hd := (half_summation hw hx).1.sub (half_summation hw hy).1
  have hn (n : ℕ) : Both (legWeight u u) ((signCoeff n:ℂ) • X^n-(signCoeff n:ℂ) • Y^n)
      (2*C*((n:ℝ)*(1/2)^n)) := by
    rw [←smul_sub]
    refine ((half_change_pow hw hu hx hy hc h n).smul _).mono ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) (signCoeff_abs_le n)
  have hl (i j : I) : 1 ≤ legWeight u u i j := one_le_mul_of_one_le_of_one_le (hu1 i) (hu1 j)
  have hb := (Both.series hl (fun n => by positivity) (half_change_series C).summable hn).2
  rw [hd.tsum_eq,(half_change_series C).tsum_eq] at hb
  exact hb

theorem half_formula (hw : StepWeight w) (hx : X.IsHermitian) (h : Both w (X*X-1) (1/2)) :
    spectralSign X hx = X*(1+weightedSignTail (X*X-1)) :=
  (weighted_sign_eq_spectral X hx (1/2) (by norm_num) (by norm_num)
    (fun i => (Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _)
        (hw.ge i j)).trans (h.1 i))).symm

theorem half_projector_change (hw : StepWeight w) (hu : Legs w u u) (hu1 : ∀ i, 1 ≤ u i)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (sx : Both w X A) (sy : Both w Y A) (ex : Both w (X*X-1) (1/2))
    (ey : Both w (Y*Y-1) (1/2)) (h : Both (legWeight u u) (X-Y) C) :
    Both (legWeight u u) ((1-positiveProjection X hx)-(1-positiveProjection Y hy))
      ((1+4*A^2)*C) := by
  have he : Both (legWeight u u) ((X*X-1)-(Y*Y-1)) (A*C+C*A) := by
    rw [show (X*X-1)-(Y*Y-1)=X*X-Y*Y by abel]
    exact sx.change_mul sy h h hu hu ha ha hc hc
  have ht := half_series_difference hw hu hu1 ex ey (by positivity) he
  have hs := sx.change_mul (half_summation hw ey).2 h ht hu hu ha (by norm_num) hc
    (by positivity)
  rw [←half_formula hw hx ex,←half_formula hw hy ey] at hs
  have eq : (1-positiveProjection X hx)-(1-positiveProjection Y hy) =
      (1/2:ℂ) • -(spectralSign X hx - spectralSign Y hy) := by
    unfold positiveProjection
    module
  rw [eq]
  refine (hs.neg.smul _).mono ?_
  norm_num
  exact le_of_eq (by ring)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.half_series_difference
#print axioms XuGap.MagneticGrid.SignedCell.half_formula
#print axioms XuGap.MagneticGrid.SignedCell.half_projector_change

/-!
# The original signed path reads an edge of the changed set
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

structure Height (n : ℕ) [NeZero n] (a : ℝ) (f : Site n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  move : ∀ x y, f x ≤ a * torusNatDist n x y + f y

variable {f : Site n → ℝ} {U V : Site n → Step → ColorMat}

def Agrees (a : ℝ) (f : Site n → ℝ) (U V : Site n → Step → ColorMat) :=
  ∀ x i, a < f x + f (torusShift n x (stepVector i)) → U x i = V x i

theorem Height.along (hf : Height n a f) (ha : 0 ≤ a)
    (x : Site n) (r : Index) : f x ≤ a*indexLength r + f (torusShift n x r) := by
  rw [←indexNatLength_cast]
  exact (hf.move _ _).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (torusNatDist_le n x _ r rfl)) ha) _)

theorem unit_length (i : Step) : indexLength (stepVector i) = 1 := by
  rcases i with ⟨μ,_|_⟩ <;> simp [indexLength,stepVector,apply_ite]

theorem Height.step (hf : Height n a f) (ha : 0 ≤ a) (x : Site n) (i : Step) :
    f x ≤ a + f (torusShift n x (stepVector i)) ∧
    f (torusShift n x (stepVector i)) ≤ a + f x := by
  constructor
  · simpa only [unit_length,mul_one] using hf.along ha x (stepVector i)
  · refine (hf.move _ x).trans ?_
    rw [torusNatDist_symm n _ x]
    have h : (torusNatDist n x (torusShift n x (stepVector i)):ℝ) ≤ 1 := by
      rw [← unit_length i,←indexNatLength_cast]
      exact_mod_cast torusNatDist_le n x _ (stepVector i) rfl
    exact add_le_add_right (mul_le_of_le_one_right ha h) (f x)

theorem Height.word (hf : Height n a f) (ha : 0 ≤ a) (x : Site n) (l : List Step) :
    f (torusShift n x (displacement stepVector l)) ≤ a*l.length + f x := by
  induction l generalizing x with
  | nil => simp [displacement,torusShift_zero]
  | cons i l ih =>
    rw [show displacement stepVector (i::l)=stepVector i + displacement stepVector l
      by simp [displacement],←torusShift_add,List.length_cons,Nat.cast_succ]
    exact (ih _).trans (by linarith [(hf.step ha x i).2])

theorem Agrees.read (h : Agrees a f U V) (hf : Height n a f) (ha : 0 ≤ a)
    (x : Site n) (l : List Step) (he : matrixGridPath n U x l ≠ matrixGridPath n V x l) :
    f x + f (torusShift n x (displacement stepVector l)) ≤ a*l.length := by
  induction l generalizing x with
  | nil => exact (he rfl).elim
  | cons i l ih =>
    by_cases hp : a < f x + f (torusShift n x (stepVector i))
    · have hh : matrixGridPath n U (torusShift n x (stepVector i)) l ≠
          matrixGridPath n V (torusShift n x (stepVector i)) l := by
        intro eq
        apply he
        rw [matrixGridPath,matrixGridPath,h x i hp,eq]
      rw [show displacement stepVector (i::l)=stepVector i + displacement stepVector l
        by simp [displacement],←torusShift_add,List.length_cons,Nat.cast_succ]
      linarith [ih _ hh,(hf.step ha x i).1]
    · rw [show displacement stepVector (i::l)=stepVector i + displacement stepVector l
        by simp [displacement],←torusShift_add,List.length_cons,Nat.cast_succ]
      linarith [hf.word ha (torusShift n x (stepVector i)) l]

theorem Agrees.travel (h : Agrees a f U V) (hf : Height n a f) (ha : 0 ≤ a)
    (x : Site n) (r : Index)
    (he : physicalOrderTransport n U x r ≠ physicalOrderTransport n V x r) :
    f x + f (torusShift n x r) ≤ a*indexLength r := by
  by_contra hn
  apply he
  rw [physicalOrderTransport_color,physicalOrderTransport_color]
  congr 1
  unfold matrixOrderTransport
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  by_contra hne
  apply hn
  simpa only [orderWord_displacement,orderWord_length] using h.read hf ha x (orderWord r σ) hne

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Height
#print axioms XuGap.MagneticGrid.SignedCell.Agrees
#print axioms XuGap.MagneticGrid.SignedCell.Height.along
#print axioms XuGap.MagneticGrid.SignedCell.unit_length
#print axioms XuGap.MagneticGrid.SignedCell.Height.step
#print axioms XuGap.MagneticGrid.SignedCell.Height.word
#print axioms XuGap.MagneticGrid.SignedCell.Agrees.read
#print axioms XuGap.MagneticGrid.SignedCell.Agrees.travel

/-!
# Direct summation over changed paths of the transported sign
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

open XuGap.ActualMagneticTransportedConvolution
open XuGap.ActualMagneticGroupedDefect
variable {f : Site n → ℝ} {U V : Site n → Step → ColorMat}

theorem Agrees.signed {A A' : Config n} (h : Agrees a f (nativeU A) (nativeU A'))
    (χ : Fin 4 → ℂ) :
    Agrees a f (charU χ (nativeU A)) (charU χ (nativeU A')) :=
  fun x i hx => by unfold charU; rw [h _ _ hx]

theorem kernel_sub_entry (k : ℕ) (hu : ∀ x i, ‖(colorLift (U x i):COp)‖ ≤ 1)
    (hv : ∀ x i, ‖(colorLift (V x i):COp)‖ ≤ 1) (x y : Site n) :
    physicalSignKernel n k U x y - physicalSignKernel n k V x y =
      ∑' r : Index, if torusShift n x r = y then
        QColor k r * (physicalOrderTransport n U x r - physicalOrderTransport n V x r) else 0 := by
  have hs (T : Site n → Step → ColorMat) (ht : ∀ x i, ‖(colorLift (T x i):COp)‖ ≤ 1) :
      Summable (fun r : Index => if torusShift n x r = y then
        QColor k r * physicalOrderTransport n T x r else 0) :=
    Summable.of_norm_bounded _ (QColor_summable k) (transportedKernel_term_norm (torusShift n)
      (physicalOrderTransport n T) (QColor k) (physicalOrderTransport_norm n T ht) x y)
  unfold physicalSignKernel transportedKernel
  rw [← (hs U hu).tsum_sub (hs V hv)]
  apply tsum_congr
  intro r
  by_cases h : torusShift n x r=y <;> simp [h,mul_sub]

theorem Agrees.kernel (h : Agrees a f U V) (hf : Height n a f) (ha : 0 ≤ a) (ha' : a ≤ nativeRate)
    (k : ℕ) (hu : ∀ x i, ‖(colorLift (U x i):COp)‖ ≤ 1)
    (hv : ∀ x i, ‖(colorLift (V x i):COp)‖ ≤ 1) (x : Site n) :
    ∑ y, (Real.exp (f x)*Real.exp (f y)) *
        ‖physicalSignKernel n k U x y - physicalSignKernel n k V x y‖ ≤ 2 * nativeMoment 0 := by
  let w (y : Site n) := Real.exp (f x)*Real.exp (f y)
  let D (r : Index) := QColor k r * (physicalOrderTransport n U x r - physicalOrderTransport n V x r)
  have hw (y) : 1 ≤ w y :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (hf.nonneg x)) (Real.one_le_exp (hf.nonneg y))
  have hb (r : Index) : w (torusShift n x r)*‖D r‖ ≤
      2*(Real.exp (nativeRate * indexLength r)*‖QColor k r‖) := by
    by_cases he : physicalOrderTransport n U x r = physicalOrderTransport n V x r
    · simp only [D,he,sub_self,mul_zero,norm_zero]
      positivity
    have hl : w (torusShift n x r) ≤ Real.exp (nativeRate * indexLength r) := by
      rw [show w (torusShift n x r)=Real.exp (f x+f (torusShift n x r)) by rw [Real.exp_add]]
      exact Real.exp_le_exp.mpr ((h.travel hf ha x r he).trans
        (mul_le_mul_of_nonneg_right ha' (length_nonneg r)))
    have hn : ‖D r‖ ≤ ‖QColor k r‖ * (1+1) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (physicalOrderTransport_norm n U hu x r)
          (physicalOrderTransport_norm n V hv x r))) (norm_nonneg _))
    exact (mul_le_mul hl hn (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  have hs := (QColor_m0_summable k).mul_left 2
  have hd := Summable.of_nonneg_of_le (fun r => mul_nonneg (zero_le_one.trans (hw _))
    (norm_nonneg _)) hb hs
  simp_rw [kernel_sub_entry k hu hv x]
  refine (infinite_endpoint_group_bound w hw (torusShift n x) D hd).trans
    ((hd.tsum_le_tsum hb hs).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (QColor_m0_bound k) (by norm_num)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Agrees.signed
#print axioms XuGap.MagneticGrid.SignedCell.kernel_sub_entry
#print axioms XuGap.MagneticGrid.SignedCell.Agrees.kernel

/-!
# Twelve physical spin and color entries per transported row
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

def legSite (f : Site n → ℝ) (i : FullIndex n) := Real.exp (f i.1)

theorem Height.large (hf : Height n a f) (i : FullIndex n) : 1 ≤ legSite f i :=
  Real.one_le_exp (hf.nonneg _)

theorem Height.native (hf : Height n a f) (ha : a ≤ nativeRate) :
    Legs (fullWeight n) (legSite f) (legSite f) := by
  have ht (i j : FullIndex n) : legSite f i ≤ fullWeight n i j * legSite f j := by
    unfold legSite fullWeight torusWeight
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr ((hf.move _ _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)) _))
  refine ⟨fun _ _ => (Real.exp_pos _).le,fun _ => (Real.exp_pos _).le,
    fun _ => (Real.exp_pos _).le,ht,?_⟩
  intro i j
  rw [mul_comm,fullWeight,torusWeight_symm]
  exact ht j i

theorem full_step (n : ℕ) [NeZero n] : StepWeight (fullWeight n) :=
  ⟨fun _ _ => torusWeight_ge n nativeRate nativeRate_nonneg _ _,
   fun _ => torusWeight_diagonal n nativeRate _,
   fun _ _ _ => torusWeight_triangle n nativeRate nativeRate_nonneg _ _ _⟩

theorem char_full_bound (hχ : ∀ i, ‖χ i‖ = 1) (k : ℕ) (A : Config n) :
    Both (fullWeight n) (charSignSource χ k A) (12*nativeMoment 0) := by
  have hu := charU_norm χ hχ _ (native_norm A)
  exact ⟨flatten_row _ _ (physicalSignKernel_row n k _ hu),
    flatten_col _ _ (physicalSignKernel_col n k _ hu (charU_star χ hχ _ (native_star A)))⟩

theorem row_star_bound {X : Matrix I I ℂ} [Fintype I] {u : I → ℝ} {C : ℝ}
    (hs : X.IsHermitian) (hr : ∀ i, ∑ j, legWeight u u i j * ‖X i j‖ ≤ C) :
    Both (legWeight u u) X C := by
  refine ⟨hr,?_⟩
  intro j
  refine (Finset.sum_congr rfl (g:=fun i => legWeight u u j i * ‖X j i‖)
    (fun i _ => ?_)).le.trans (hr j)
  have h : star (X j i) = X i j := congrArg (fun Z : Matrix I I ℂ => Z i j) hs.eq
  simp only [←h,norm_star,legWeight,mul_comm (u i)]

theorem char_full_change {U V : Site n → Step → ColorMat} (k : ℕ)
    (hf : Height n a f) (ha : 0 ≤ a) (ha' : a ≤ nativeRate)
    (h : Agrees a f U V)
    (hu : ∀ x i, ‖(colorLift (U x i):COp)‖ ≤ 1)
    (hv : ∀ x i, ‖(colorLift (V x i):COp)‖ ≤ 1)
    (hs : (actualSignMatrix n k U - actualSignMatrix n k V).IsHermitian) :
    Both (legWeight (legSite f) (legSite f))
      (actualSignMatrix n k U-actualSignMatrix n k V) (2*(12*nativeMoment 0)) := by
  let B := physicalSignKernel n k U
  let B' := physicalSignKernel n k V
  apply row_star_bound hs
  intro i
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ y : Site n, ∑ _j : CIndex, (Real.exp (f i.1)*Real.exp (f y))*‖B i.1 y - B' i.1 y‖ := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ => ?_
      change _ * ‖colorEntry (B i.1 y) i.2 j - colorEntry (B' i.1 y) i.2 j‖ ≤ _
      rw [←colorEntry_sub]
      exact mul_le_mul_of_nonneg_left (colorEntry_norm _ _ _)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = 12 * ∑ y, (Real.exp (f i.1)*Real.exp (f y))*‖B i.1 y - B' i.1 y‖ := by
      simp [Fintype.card_prod,Finset.mul_sum,nsmul_eq_mul]
    _ ≤ 2*(12*nativeMoment 0) := by
      have ht := h.kernel hf ha ha' k hu hv i.1
      exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤12)).trans_eq (by ring)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.legSite
#print axioms XuGap.MagneticGrid.SignedCell.Height.large
#print axioms XuGap.MagneticGrid.SignedCell.Height.native
#print axioms XuGap.MagneticGrid.SignedCell.full_step
#print axioms XuGap.MagneticGrid.SignedCell.char_full_bound
#print axioms XuGap.MagneticGrid.SignedCell.row_star_bound
#print axioms XuGap.MagneticGrid.SignedCell.char_full_change
