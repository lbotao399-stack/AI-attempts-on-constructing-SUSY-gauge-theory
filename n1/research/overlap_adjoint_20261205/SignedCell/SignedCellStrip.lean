import SignedCellProduct
import SignedCellAdjoint

/-!
# From the holomorphic free cell symbol to absolute cover prices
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

open XuGap.ActualNativeActualContour
open XuGap.ActualNativeTorusLift
open XuGap.ActualNativeHaarConvolution (coeffCLM coeffCLM_apply)

abbrev Extension (I J : Type) := CArgs → Matrix (I × Fin 4) (J × Fin 4) ℂ

structure Continues (F : Sym I J) (f : Extension I J) (c : ℝ) : Prop where
  regular : ∀ z : CArgs, (∀ μ, |(z μ).im| < c) →
    ∀ i j, DifferentiableAt ℂ (fun p => f p i j) z
  periodic : ∀ z : CArgs, ∀ r : Index,
    f (fun μ => z μ + (r μ:ℂ)*(2*(Real.pi:ℂ))) = f z
  real : ∀ x : Torus, ∀ i j, F i j x = f (complexPoint (circleRep x) 0) i j

variable {F : Sym I J} {G : Sym J K} {f : Extension I J} {g : Extension J K} {c D : ℝ}

theorem Continues.mul [Fintype J] (h : Continues F f c) (k : Continues G g c) :
    Continues (F*G) (fun z => f z * g z) c := by
  constructor
  · intro z hz i j
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.sum (A:=fun l p => f p i l * g p l j) fun l _ => (h.regular z hz i l).mul (k.regular z hz l j)
  · intro z r
    rw [h.periodic,k.periodic]
  · intro x i j
    simp only [Matrix.mul_apply,ContinuousMap.sum_apply,ContinuousMap.mul_apply,h.real,k.real]

theorem Continues.sub {G : Sym I J} {g : Extension I J}
    (h : Continues F f c) (k : Continues G g c) :
    Continues (F-G) (fun z => f z - g z) c := by
  constructor
  · exact fun z hz i j => (h.regular z hz i j).sub (k.regular z hz i j)
  · intro z r
    rw [h.periodic,k.periodic]
  · intro x i j
    simp only [Matrix.sub_apply,ContinuousMap.sub_apply,h.real,k.real]

theorem Continues.one [DecidableEq I] (c : ℝ) :
    Continues (1 : Sym I I) (fun _ => 1) c := by
  constructor
  · exact fun _ _ _ _ => differentiableAt_const _
  · exact fun _ _ => rfl
  · intro x i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem Continues.entry (h : Continues F f c) (hb : 0 < b) (hc : b < c)
    (i : I × Fin 4) (j : J × Fin 4)
    (he : ∀ z : CArgs, (∀ μ, |(z μ).im| ≤ b) → ‖f z i j‖ ≤ D) (r : Index) :
    ‖coeffCLM r (F i j)‖ ≤ D * Real.exp (-b*indexLength r) := by
  rw [coeffCLM_apply,show (⇑(F i j)) = (fun x => f (complexPoint (circleRep x) 0) i j)
    from funext fun x => h.real x i j]
  exact strip_Haar_actual_bound (fun z => f z i j) c D b (hb.trans hc) hb hc
    (fun z hz => h.regular z hz i j) (fun z s => congrArg (fun A => A i j) (h.periodic z s)) he r

variable [NeZero L] [Fintype I] [Fintype J]

theorem Continues.decay (h : Continues F f c) (hb : 0 < b) (hd : 0 ≤ D)
    (hc : 3*b/(L:ℝ)^2 < c)
    (he : ∀ z : CArgs, (∀ μ, |(z μ).im| ≤ 3*b/(L:ℝ)^2) → ∀ i j, ‖f z i j‖ ≤ D) :
    Decay L b (coeff F) (16*D) := by
  have hl := width (L:=L)
  intro r
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [mul_assoc]
  exact spinBlock_norm _ (fun μ ν => h.entry (by positivity) hc (i,μ) (j,ν)
    (fun z hz => he z hz _ _) r)

theorem Continues.paid {T t : ℝ} (h : Continues F f c)
    (hb : 0 < b) (hd : 0 ≤ D) (ht : 0 ≤ t) (ht' : t ≤ T*(L:ℝ)^4)
    (hc : 3*b/(L:ℝ)^2 < c)
    (he : ∀ z : CArgs, (∀ μ, |(z μ).im| ≤ 3*b/(L:ℝ)^2) → ∀ i j, ‖f z i j‖ ≤ D) :
    Paid L (rate L b) t (coeff F) (coverCost b T * (16*D) * (L:ℝ)^12) :=
  (h.decay hb hd hc he).paid hb (by positivity) ht ht'

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Extension
#print axioms XuGap.MagneticGrid.SignedCell.Continues
#print axioms XuGap.MagneticGrid.SignedCell.Continues.mul
#print axioms XuGap.MagneticGrid.SignedCell.Continues.sub
#print axioms XuGap.MagneticGrid.SignedCell.Continues.one
#print axioms XuGap.MagneticGrid.SignedCell.Continues.entry
#print axioms XuGap.MagneticGrid.SignedCell.Continues.decay
#print axioms XuGap.MagneticGrid.SignedCell.Continues.paid

/-!
# Operator bounds and the holomorphic matrix on the fine cover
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

open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualNativeActualContour (CArgs complexPoint)
open XuGap.ActualNativeTorusLift (Torus circleRep)
open Matrix

variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
variable {c C D : ℝ}

theorem operator_entry (A : Matrix I J ℂ) (i : I) (j : J) : ‖A i j‖ ≤ ‖A‖ := by
  classical
  let v := EuclideanSpace.single j (1 : ℂ)
  let u := EuclideanSpace.single i (1 : ℂ)
  let y := (EuclideanSpace.equiv I ℂ).symm (A *ᵥ v)
  have e : ⟪u,y⟫_ℂ = A i j := by
    rw [EuclideanSpace.inner_single_left]
    change star (1:ℂ) * (A *ᵥ v) i = A i j
    simp [v,mulVec,dotProduct,EuclideanSpace.single_apply,mul_ite,Finset.sum_ite_eq,eq_comm]
  have h := l2_opNorm_mulVec A v
  rw [←e]
  refine (norm_inner_le_norm _ _).trans ?_
  have hu : ‖u‖ = 1 := by simp [u,EuclideanSpace.norm_single]
  have hv : ‖v‖ = 1 := by simp [v,EuclideanSpace.norm_single]
  rw [hu,one_mul]
  exact h.trans_eq (by rw [hv,mul_one])

theorem matrix_regular (f : CArgs → Matrix I J ℂ) {z : CArgs}
    (hf : ∀ i j, DifferentiableAt ℂ (fun p => f p i j) z) : DifferentiableAt ℂ f z := by
  classical
  have h : f = fun p => ∑ i : I, ∑ j : J, f p i j • stdBasisMatrix i j (1 : ℂ) := by
    funext p
    ext l k
    simp [Matrix.sum_apply,stdBasisMatrix,smul_ite,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
  rw [h]
  exact DifferentiableAt.sum (A := fun i p =>
    ∑ j : J, f p i j • stdBasisMatrix i j (1:ℂ)) fun i _ =>
    DifferentiableAt.sum (A := fun j p => f p i j • stdBasisMatrix i j (1:ℂ))
      fun j _ => (hf i j).smul (differentiableAt_const _)

structure Strip (F : Sym I J) (f : Extension I J) (c C : ℝ) : Prop extends Continues F f c where
  cap : ∀ z : CArgs, (∀ μ, |(z μ).im| < c) → ‖f z‖ ≤ C

variable {F : Sym I J} {G : Sym J K} {f : Extension I J} {g : Extension J K}

theorem Strip.analytic (h : Strip F f c C) {z : CArgs} (hz : ∀ μ, |(z μ).im| < c) :
    DifferentiableAt ℂ f z := matrix_regular _ (h.regular z hz)

theorem Strip.mul (h : Strip F f c C) (k : Strip G g c D) (hc : 0 ≤ C) :
    Strip (F*G) (fun z => f z * g z) c (C*D) :=
  ⟨h.toContinues.mul k.toContinues, fun z hz =>
    (l2_opNorm_mul _ _).trans (mul_le_mul (h.cap z hz) (k.cap z hz) (norm_nonneg _) hc)⟩

theorem Strip.sub {G : Sym I J} {g : Extension I J} (h : Strip F f c C) (k : Strip G g c D) :
    Strip (F-G) (fun z => f z - g z) c (C+D) :=
  ⟨h.toContinues.sub k.toContinues, fun z hz =>
    (norm_sub_le _ _).trans (add_le_add (h.cap z hz) (k.cap z hz))⟩

theorem Strip.one [DecidableEq I] (c : ℝ) : Strip (1 : Sym I I) (fun _ => 1) c 1 :=
  ⟨Continues.one c,fun _ _ => by
    have e := l2_opNorm_conjTranspose_mul_self (1 : Matrix (I × Fin 4) (I × Fin 4) ℂ)
    rw [conjTranspose_one, Matrix.one_mul] at e
    nlinarith⟩

theorem Strip.price [NeZero L] {T t : ℝ} (h : Strip F f c D)
    (hb : 0 < b) (hd : 0 ≤ D) (ht : 0 ≤ t) (ht' : t ≤ T*(L:ℝ)^4)
    (hc : 3*b/(L:ℝ)^2 < c) :
    Paid L (rate L b) t (coeff F) (coverCost b T * (16*D) * (L:ℝ)^12) :=
  h.toContinues.paid hb hd ht ht' hc (fun z hz i j =>
    (operator_entry (f z) i j).trans (h.cap z fun μ => (hz μ).trans_lt hc))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.operator_entry
#print axioms XuGap.MagneticGrid.SignedCell.matrix_regular
#print axioms XuGap.MagneticGrid.SignedCell.Strip
#print axioms XuGap.MagneticGrid.SignedCell.Strip.analytic
#print axioms XuGap.MagneticGrid.SignedCell.Strip.mul
#print axioms XuGap.MagneticGrid.SignedCell.Strip.sub
#print axioms XuGap.MagneticGrid.SignedCell.Strip.one
#print axioms XuGap.MagneticGrid.SignedCell.Strip.price

/-!
# Pointwise inversion on the real torus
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
open XuGap.ActualNativeActualContour
open XuGap.ActualNativeTorusLift

def atPoint (F : Sym I J) (x : Torus) : Matrix (I × Fin 4) (J × Fin 4) ℂ :=
  fun i j => F i j x

theorem atPoint_continuous (F : Sym I J) : Continuous (atPoint F) :=
  continuous_matrix (fun i j => (F i j).continuous)

theorem atPoint_mul [Fintype J] (F : Sym I J) (G : Sym J K) (x : Torus) :
    atPoint (F*G) x = atPoint F x * atPoint G x := by
  ext i j
  simp only [atPoint,Matrix.mul_apply,ContinuousMap.sum_apply,ContinuousMap.mul_apply]

theorem atPoint_star (F : Sym I J) (x : Torus) :
    atPoint Fᴴ x = (atPoint F x)ᴴ := rfl

theorem atPoint_one [DecidableEq I] (x : Torus) : atPoint (1 : Sym I I) x = 1 := by
  ext i j
  by_cases h : i=j <;> simp [atPoint,Matrix.one_apply,h]

theorem symbol_eq (F G : Sym I J) (h : ∀ x, atPoint F x = atPoint G x) : F = G := by
  ext i j x
  exact congrArg (fun A => A i j) (h x)

theorem Continues.atPoint_eq {F : Sym I J} {f : Extension I J} {c : ℝ}
    (h : Continues F f c) (x : Torus) :
    atPoint F x = f (complexPoint (circleRep x) 0) := by
  ext i j
  exact h.real x i j

theorem Continues.momentum {F : Sym I J} {f : Extension I J} {c : ℝ}
    (h : Continues F f c) (p : RealArgs) :
    atPoint F (circleMap (fun μ => p μ/(2*Real.pi))) = f (fun μ => (p μ:ℂ)) := by
  let x := fun μ => p μ/(2*Real.pi)
  obtain ⟨r,he⟩ := sameCircle_int_shift (circleRep (circleMap x)) x (circleRep_right _)
  have hi : complexPoint (circleRep (circleMap x)) 0 =
      fun μ => (p μ:ℂ) + (r μ:ℂ) * (2*(Real.pi:ℂ)) := by
    rw [he]
    funext μ
    simp [complexPoint,x]
    field_simp [Real.pi_ne_zero]
  rw [h.atPoint_eq,hi,h.periodic]

variable [Fintype I] [DecidableEq I]

def inverseSymbol (F : Sym I I) (h : ∀ x, IsUnit (atPoint F x)) : Sym I I :=
  fun i j => ⟨fun x => Ring.inverse (atPoint F x) i j, by
    have hc : Continuous (fun x => Ring.inverse (atPoint F x)) :=
      continuous_iff_continuousAt.mpr (fun x =>
        (differentiableAt_inverse (𝕜:=ℂ) (h x)).continuousAt.comp
          (atPoint_continuous F).continuousAt)
    exact hc.matrix_elem i j⟩

theorem atPoint_inverse (F : Sym I I) (h : ∀ x, IsUnit (atPoint F x)) (x : Torus) :
    atPoint (inverseSymbol F h) x = Ring.inverse (atPoint F x) := rfl

theorem symbol_inverse (F : Sym I I) (h : ∀ x, IsUnit (atPoint F x)) :
    F * inverseSymbol F h = 1 ∧ inverseSymbol F h * F = 1 := by
  constructor
  · apply symbol_eq
    intro x
    rw [atPoint_mul,atPoint_inverse,atPoint_one,Ring.mul_inverse_cancel _ (h x)]
  · apply symbol_eq
    intro x
    rw [atPoint_mul,atPoint_inverse,atPoint_one,Ring.inverse_mul_cancel _ (h x)]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.atPoint
#print axioms XuGap.MagneticGrid.SignedCell.atPoint_continuous
#print axioms XuGap.MagneticGrid.SignedCell.atPoint_mul
#print axioms XuGap.MagneticGrid.SignedCell.atPoint_star
#print axioms XuGap.MagneticGrid.SignedCell.atPoint_one
#print axioms XuGap.MagneticGrid.SignedCell.symbol_eq
#print axioms XuGap.MagneticGrid.SignedCell.Continues.atPoint_eq
#print axioms XuGap.MagneticGrid.SignedCell.Continues.momentum
#print axioms XuGap.MagneticGrid.SignedCell.inverseSymbol
#print axioms XuGap.MagneticGrid.SignedCell.atPoint_inverse
#print axioms XuGap.MagneticGrid.SignedCell.symbol_inverse

/-!
# A real inverse bounds the complex inverse without a dimension factor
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

open XuGap.ActualNativeActualContour (CArgs)
open XuGap.ActualNativeStripSeparation (strip polystrip_variation)
variable {c B C : ℝ}

theorem perturb {E : Type} [NormedRing E] [CompleteSpace E] (X Y : E)
    (hx : IsUnit X) (hb : ‖Ring.inverse X‖ ≤ B) (he : B * ‖Y-X‖ ≤ 1/2) :
    IsUnit Y ∧ ‖Ring.inverse Y‖ ≤ 2*B := by
  have h : ‖Ring.inverse X * (X-Y)‖ ≤ 1/2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans he
  have hu := isUnit_one_sub_of_norm_lt_one (h.trans_lt (by norm_num))
  have hy : IsUnit Y := by
    have hxy := hx.mul hu
    rwa [mul_sub,mul_one,←mul_assoc,Ring.mul_inverse_cancel _ hx,one_mul,sub_sub_cancel] at hxy
  have e : Ring.inverse Y = Ring.inverse X + Ring.inverse X * (X-Y) * Ring.inverse Y := by
    rw [mul_sub,Ring.inverse_mul_cancel _ hx,sub_mul,one_mul,mul_assoc,
      Ring.mul_inverse_cancel _ hy,mul_one,add_sub_cancel]
  refine ⟨hy,?_⟩
  have h1 := (norm_add_le (Ring.inverse X) (Ring.inverse X * (X-Y) * Ring.inverse Y)).trans
    (add_le_add hb ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h
      (norm_nonneg (Ring.inverse Y)))))
  rw [←e] at h1
  linarith

theorem vertical {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : CArgs → E)
    (hc : 0 < c) (hC : 0 ≤ C) (hb : 0 ≤ b) (hbc : b ≤ c/2)
    (hf : ∀ p : CArgs, (∀ μ, |(p μ).im| < c) → DifferentiableAt ℂ f p)
    (h : ∀ p : CArgs, (∀ μ, |(p μ).im| < c) → ‖f p‖ ≤ C)
    (z : CArgs) (hz : ∀ μ, |(z μ).im| ≤ b) :
    ‖f z - f (fun μ => ((z μ).re : ℂ))‖ ≤ 4*(C/(c/4))*b := by
  let x : CArgs := fun μ => ((z μ).re : ℂ)
  by_cases he : f z - f x = 0
  · change ‖f z - f x‖ ≤ _
    rw [he,norm_zero]
    positivity
  obtain ⟨φ,hφ,hx⟩ := exists_dual_vector ℂ (f z - f x) he
  have hol (p : CArgs) (μ : Fin 4) (hp : ∀ j, |(p j).im| < c) (w : ℂ) (hw : w ∈ strip c) :
      DifferentiableAt ℂ (fun v => φ (f (Function.update p μ v))) w := by
    have ht : ∀ j, |(Function.update p μ w j).im| < c := by
      intro j
      by_cases e : j=μ
      · subst j; simpa using hw
      · rw [Function.update_of_ne e]; exact hp j
    have hm : DifferentiableAt ℂ (fun v => Function.update p μ v) w := by
      apply differentiableAt_pi.mpr
      intro j
      by_cases e : j=μ
      · subst j; simp
      · simp [Function.update_of_ne e]
    exact φ.differentiableAt.comp w ((hf _ ht).comp w hm)
  have hφf (p : CArgs) (hp : ∀ j, |(p j).im| < c) : ‖φ (f p)‖ ≤ C :=
    (φ.le_opNorm _).trans (by rw [hφ,one_mul]; exact h p hp)
  have hu := polystrip_variation (fun p => φ (f p)) c C b hc hC hb hbc hol hφf z hz
  rw [← map_sub,hx,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hu
  norm_num at hu
  exact hu

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.perturb
#print axioms XuGap.MagneticGrid.SignedCell.vertical

/-!
# A uniform inverse strip from the real free compression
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
open XuGap.ActualNativeActualContour
open XuGap.ActualNativeTorusLift
variable [Fintype I] [DecidableEq I]
variable {F : Sym I I} {f : Extension I I} {c C D B : ℝ}

def matrixCoordinate (i j : I) : Matrix I I ℂ →L[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ i j).mkContinuous 1
    (fun A => (operator_entry A i j).trans_eq (one_mul _).symm)

theorem Strip.near (h : Strip F f c C)
    (hu : ∀ x, IsUnit (atPoint F x)) (hB : ∀ x, ‖Ring.inverse (atPoint F x)‖ ≤ B)
    (hc : 0 < c) (hC : 0 ≤ C) (hb : 0 < b) (hbc : b ≤ c/2)
    (hs : B * (4*(C/(c/4))*b) ≤ 1/2) (z : CArgs) (hz : ∀ μ, |(z μ).im| < b) :
    IsUnit (f z) ∧ ‖Ring.inverse (f z)‖ ≤ 2*B := by
  let x := circleMap (fun μ => (z μ).re/(2*Real.pi))
  have e : atPoint F x = f (fun μ => ((z μ).re : ℂ)) := h.toContinues.momentum _
  have h0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hv := vertical f hc hC hb.le hbc (fun _ h' => h.analytic h') h.cap z
    (fun μ => (hz μ).le)
  rw [← e] at hv
  exact perturb (atPoint F x) (f z) (hu x) (hB x)
    ((mul_le_mul_of_nonneg_left hv h0).trans hs)

theorem Strip.inverse (h : Strip F f c C)
    (hu : ∀ x, IsUnit (atPoint F x)) (hB : ∀ x, ‖Ring.inverse (atPoint F x)‖ ≤ B)
    (hc : 0 < c) (hC : 0 ≤ C) (hb : 0 < b) (hbc : b ≤ c/2)
    (hs : B * (4*(C/(c/4))*b) ≤ 1/2) :
    Strip (inverseSymbol F hu) (fun z => Ring.inverse (f z)) b (2*B) := by
  have h' := h.near hu hB hc hC hb hbc hs
  refine ⟨⟨?_,?_,?_⟩, fun z hz => (h' z hz).2⟩
  · intro z hz i j
    have hd := (h.analytic (z:=z) fun μ => (hz μ).trans (by linarith : b<c)).inverse (h' z hz).1
    exact (matrixCoordinate i j).differentiableAt.comp z hd
  · intro z r
    rw [h.periodic]
  · intro x i j
    change atPoint (inverseSymbol F hu) x i j = _
    rw [atPoint_inverse,h.toContinues.atPoint_eq]

theorem Strip.inverse_price [NeZero L] {T t : ℝ} (h : Strip F f c C)
    (hu : ∀ x, IsUnit (atPoint F x))
    (hB : ∀ x, ‖Ring.inverse (atPoint F x)‖ ≤ B*(L:ℝ)^2)
    (hc : 0 < c) (hC : 0 ≤ C) (hb : 0 < b) (hbc : 4*b ≤ c/2)
    (hs : B * (4*(C/(c/4))*(4*b)) ≤ 1/2)
    (ht : 0 ≤ t) (ht' : t ≤ T*(L:ℝ)^4) :
    Paid L (rate L b) t (coeff (inverseSymbol F hu))
      (coverCost b T * (32*B) * (L:ℝ)^14) := by
  have hl := width (L:=L)
  have hl' : 0 < (L:ℝ)^2 := by positivity
  have h0 : 0 ≤ B*(L:ℝ)^2 := (norm_nonneg _).trans (hB 0)
  have hwide : 4*b/(L:ℝ)^2 ≤ c/2 :=
    (div_le_self (by positivity) (one_le_pow₀ hl)).trans hbc
  have hr : B*(L:ℝ)^2 * (4*(C/(c/4))*(4*b/(L:ℝ)^2)) ≤ 1/2 := by
    refine le_trans (le_of_eq ?_) hs
    field_simp
    ring
  have h' := h.inverse hu hB hc hC (by positivity) hwide hr
  exact (h'.price hb (mul_nonneg (by norm_num) h0) ht ht'
    ((div_lt_div_of_pos_right (by linarith) hl') :
      3*b/(L:ℝ)^2 < 4*b/(L:ℝ)^2)).mono (le_of_eq (by ring))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.matrixCoordinate
#print axioms XuGap.MagneticGrid.SignedCell.Strip.near
#print axioms XuGap.MagneticGrid.SignedCell.Strip.inverse
#print axioms XuGap.MagneticGrid.SignedCell.Strip.inverse_price

/-!
# Holomorphic continuation of the real adjoint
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

open scoped Matrix.L2OpNorm Topology
open XuGap.ActualNativeActualContour (CArgs complexPoint)
open Matrix

def reflectedDerivative (g : CArgs →L[ℂ] ℂ) : CArgs →L[ℂ] ℂ where
  toFun x := star (g (star x))
  map_add' _ _ := by simp
  map_smul' a x := by simp [star_smul]
  cont := (g.continuous.comp continuous_star).star

theorem reflected_differentiable {f : CArgs → ℂ} {z : CArgs}
    (hf : DifferentiableAt ℂ f (star z)) :
    DifferentiableAt ℂ (fun p => star (f (star p))) z := by
  let g := fderiv ℂ f (star z)
  have h : HasFDerivAt f g (star z) := hf.hasFDerivAt
  apply HasFDerivAt.differentiableAt (f':=reflectedDerivative g)
  have ht : Filter.Tendsto (star : CArgs → CArgs) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_star.tendsto (0:CArgs))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at h ⊢
  intro ε hε
  filter_upwards [ht.eventually (h hε)] with x hx
  change ‖star (f (star (z+x))) - star (f (star z)) - star (g (star x))‖ ≤ ε * ‖x‖
  rw [star_add,← star_sub,← star_sub,norm_star]
  simpa only [norm_star] using hx

def reflected (f : Extension I J) : Extension J I :=
  fun z => (f (star z))ᴴ

theorem star_width {c : ℝ} {z : CArgs} (hz : ∀ μ, |(z μ).im| < c) :
    ∀ μ, |(star z μ).im| < c := by
  intro μ
  simpa [Complex.star_def] using hz μ

theorem Continues.reflect {F : Sym I J} {f : Extension I J} {c : ℝ} (h : Continues F f c) :
    Continues Fᴴ (reflected f) c := by
  constructor
  · intro z hz i j
    exact reflected_differentiable (f:=fun p => f p j i)
      (h.regular _ (star_width hz) j i)
  · intro z r
    have e : star (fun μ => z μ + (r μ:ℂ)*(2*(Real.pi:ℂ))) =
        fun μ => star z μ + (r μ:ℂ)*(2*(Real.pi:ℂ)) := by
      funext μ
      simp [Complex.star_def]
    simp only [reflected,e,h.periodic]
  · intro x i j
    have e : star (complexPoint (ActualNativeTorusLift.circleRep x) 0) =
        complexPoint (ActualNativeTorusLift.circleRep x) 0 := by
      funext μ
      simp [complexPoint,Complex.star_def]
    simp only [reflected,e,conjTranspose_apply,ContinuousMap.star_apply,h.real]

theorem Strip.star [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {F : Sym I J} {f : Extension I J} {c C : ℝ} (h : Strip F f c C) :
    Strip Fᴴ (reflected f) c C := by
  refine ⟨h.toContinues.reflect,?_⟩
  intro z hz
  rw [reflected,l2_opNorm_conjTranspose]
  exact h.cap _ (star_width hz)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.reflectedDerivative
#print axioms XuGap.MagneticGrid.SignedCell.reflected_differentiable
#print axioms XuGap.MagneticGrid.SignedCell.reflected
#print axioms XuGap.MagneticGrid.SignedCell.star_width
#print axioms XuGap.MagneticGrid.SignedCell.Continues.reflect
#print axioms XuGap.MagneticGrid.SignedCell.Strip.star

/-!
# Shifting both kernels by the same scalar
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
open XuGap.ActualNativeActualContour
open XuGap.ActualNativeTorusLift
open Matrix

variable [Fintype I] [Fintype J] [DecidableEq J]
variable {F G : Sym I J} {f g : Extension I J} {c C D : ℝ}

theorem Strip.add (h : Strip F f c C) (k : Strip G g c D) :
    Strip (F+G) (fun z => f z + g z) c (C+D) := by
  refine ⟨⟨?_,?_,?_⟩, fun z hz => (norm_add_le _ _).trans
    (add_le_add (h.cap z hz) (k.cap z hz))⟩
  · exact fun z hz i j => (h.regular z hz i j).add (k.regular z hz i j)
  · intro z r
    rw [h.periodic,k.periodic]
  · intro x i j
    simp only [Matrix.add_apply,ContinuousMap.add_apply,h.real,k.real]

theorem Strip.smul (h : Strip F f c C) (w : ℂ) :
    Strip (w • F) (fun z => w • f z) c (‖w‖*C) := by
  refine ⟨⟨?_,?_,?_⟩, fun z hz => (norm_smul_le w (f z)).trans
    (mul_le_mul_of_nonneg_left (h.cap z hz) (norm_nonneg _))⟩
  · intro z hz i j
    exact (differentiableAt_const w).smul (h.regular z hz i j)
  · intro z r
    rw [h.periodic]
  · intro x i j
    simp only [Matrix.smul_apply,ContinuousMap.smul_apply,h.real]

theorem Strip.mono (h : Strip F f c C) (he : C ≤ D) : Strip F f c D :=
  ⟨h.toContinues,fun z hz => (h.cap z hz).trans he⟩

variable [DecidableEq I] {F : Sym I I} {f : Extension I I} {ω : ℂ}

theorem Strip.shift (h : Strip F f c C) (hw : ‖ω‖ ≤ 1) :
    Strip (F - ω • (1 : Sym I I)) (fun z => f z - ω • (1 : Matrix (I×Fin 4) (I×Fin 4) ℂ))
      c (C+1) :=
  (h.sub ((Strip.one _).smul ω)).mono (add_le_add le_rfl (by simpa using hw))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem coeff_smul (w : ℂ) (F : Sym I J) (r : Index) :
    coeff (w • F) r = w • coeff F r := by
  ext i j : 1
  simp only [coeff,spinBlock,Matrix.smul_apply,map_smul,Finset.smul_sum,smul_smul,smul_eq_mul]

theorem lift_shift [NeZero m] [NeZero L] {t : ℝ} (V : Links m L) (p : Off L I)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hi : (Fintype.card I : ℝ)*12 ≤ t)
    (h : Paid L a t (coeff F) C) (ω : ℂ) :
    lift V p p (coeff (F - ω • (1 : Sym I I))) = lift V p p (coeff F) - ω • 1 := by
  have hf := (lift_bound V p p ha ht hi hi h).1
  have hs : HasSum (fun r => atom V p p r (coeff (ω • (1 : Sym I I)) r)) (ω • 1) := by
    simp_rw [coeff_smul,atom_smul]
    exact (one_sum V p).const_smul ω
  rw [lift_sub V p hf hs.summable]
  exact congrArg (fun Y => lift V p p (coeff F) - Y) hs.tsum_eq

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Strip.add
#print axioms XuGap.MagneticGrid.SignedCell.Strip.smul
#print axioms XuGap.MagneticGrid.SignedCell.Strip.mono
#print axioms XuGap.MagneticGrid.SignedCell.Strip.shift
#print axioms XuGap.MagneticGrid.SignedCell.coeff_smul
#print axioms XuGap.MagneticGrid.SignedCell.lift_shift
