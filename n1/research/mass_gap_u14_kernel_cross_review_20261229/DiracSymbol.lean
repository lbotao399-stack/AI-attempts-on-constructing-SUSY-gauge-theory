import CovariantSeam
import WordMoment
import ThetaSmooth
import XuGap.ActualU1WilsonFrameU01
import WeakEquation

/-! # The covariant Dirac operator as a first order system with smooth coefficients -/
noncomputable section
namespace XuGap.MagneticKernel
open XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (SU2 colorBasis gammaSpin)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1WilsonFrameU01 (gamma_star gamma_sq gamma_cliff)
open XuGap.MagneticSpin947 (Spin)
open XuGap.WeakRegularity (complex_smul)

theorem comp_smooth {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : V →L[ℂ] V) {A : X → V →L[ℂ] V}
    (h : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun x => T.comp (A x)) :=
  ((ContinuousLinearMap.compL ℂ V V V T).restrictScalars ℝ).contDiff.comp h

/-- Read color `k` and place it in color `j`. -/
def colorUnit (j k : Fin 3) : Fiber →L[ℂ] Fiber :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => asSite.symm (Pi.single j (v k))
      map_add' := fun u v => by
        rw [PiLp.add_apply,Pi.single_add,map_add]
      map_smul' := fun c v => by
        rw [PiLp.smul_apply,Pi.single_smul,map_smul]; rfl }

theorem colorUnit_apply (j k l : Fin 3) (v : Fiber) :
    colorUnit j k v l = if l = j then v k else 0 := by
  change (Pi.single j (v k) : Fin 3 → Spin) l = _
  rw [Pi.single_apply]

def colorMap (c : Fin 3 → Fin 3 → ℝ) : Fiber →L[ℂ] Fiber :=
  ∑ j, ∑ k, (c j k : ℝ) • colorUnit j k

theorem colorMap_apply (c : Fin 3 → Fin 3 → ℝ) (v : Fiber) (l : Fin 3) :
    colorMap c v l = ∑ k, (c l k : ℂ) • v k := by
  simp only [colorMap,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  have s (f : Fin 3 → Fiber) : (∑ j, f j) l = ∑ j, f j l := by
    simp only [Fin.sum_univ_three,PiLp.add_apply]
  rw [s]
  simp only [s,PiLp.smul_apply,colorUnit_apply,smul_ite,smul_zero,Complex.coe_smul]
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ h
    simp [h.symm]
  · simp

theorem colorMap_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : X → Fin 3 → Fin 3 → ℝ} (h : ∀ j k, ContDiff ℝ ∞ (fun x => c x j k)) :
    ContDiff ℝ ∞ (fun x => colorMap (c x)) :=
  ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
    (h j k).smul contDiff_const

def turn (A : Mat) : Fiber →L[ℂ] Fiber :=
  colorMap fun j k => realCoeff j (A * colorBasis k * star A)

def bracket (A : Mat) : Fiber →L[ℂ] Fiber :=
  colorMap fun j k => realCoeff j (A * colorBasis k - colorBasis k * A)

theorem turn_rotate (A : Mat) (v : Fiber) : turn A v = rotate A v := by
  apply PiLp.ext
  intro l
  rw [turn,colorMap_apply]
  rfl

theorem turn_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Mat}
    (h : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun x => turn (A x)) :=
  colorMap_smooth fun j _ => (realCoeff j).contDiff.comp
    ((h.mul contDiff_const).mul ((starL' ℝ : Mat ≃L[ℝ] Mat).contDiff.comp h))

theorem bracket_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → Mat}
    (h : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun x => bracket (A x)) :=
  colorMap_smooth fun j _ => (realCoeff j).contDiff.comp
    ((h.mul contDiff_const).sub (contDiff_const.mul h))

theorem turn_derivative {A : ℝ → Mat} {D : Mat} (h : HasDerivAt A D 0) (a : A 0 = 1)
    (s : star D = -D) {v : ℝ → Fiber} {w : Fiber} (k : HasDerivAt v w 0) :
    HasDerivAt (fun t => turn (A t) (v t)) (w + bracket D (v 0)) 0 := by
  have c (j l : Fin 3) : HasDerivAt
      (fun t => ((realCoeff j (A t * colorBasis l * star (A t)):ℝ):ℂ))
      ((realCoeff j (D * colorBasis l - colorBasis l * D):ℝ):ℂ) 0 := by
    have b := (h.mul_const (colorBasis l)).mul h.star
    rw [a,star_one,mul_one,one_mul,s,mul_neg,← sub_eq_add_neg] at b
    exact ((realCoeff j).hasFDerivAt.comp_hasDerivAt 0 b).ofReal_comp
  have p (l : Fin 3) : HasDerivAt (fun t => v t l) (w l) 0 :=
    ((PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin 3 => Spin) l).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 k
  have q : HasDerivAt (fun t => fun j : Fin 3 => ∑ l,
      ((realCoeff j (A t * colorBasis l * star (A t)):ℝ):ℂ) • v t l)
      (fun j => w j + ∑ l, ((realCoeff j (D * colorBasis l - colorBasis l * D):ℝ):ℂ) • v 0 l) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    have b := HasDerivAt.sum (u:=Finset.univ) fun l _ => (c j l).smul (p l)
    refine b.congr_deriv ?_
    have z (l : Fin 3) : realCoeff j (A 0 * colorBasis l * star (A 0)) = if l = j then 1 else 0 := by
      rw [a,one_mul,star_one,mul_one]
      change colorCoeff (colorBasis l) j = _
      rw [colorCoeff_basis]
      simp only [eq_comm]
    simp only [z,Finset.sum_add_distrib]
    congr 1
    simp
  have r := insertSpins.hasFDerivAt.comp_hasDerivAt 0 q
  have f : (fun t => turn (A t) (v t)) = insertSpins ∘ (fun t => fun j : Fin 3 => ∑ l,
      ((realCoeff j (A t * colorBasis l * star (A t)):ℝ):ℂ) • v t l) := by
    funext t
    rw [turn_rotate]
    rfl
  rw [f]
  refine r.congr_deriv ?_
  apply PiLp.ext
  intro j
  rw [PiLp.add_apply,bracket,colorMap_apply]
  rfl

theorem edge_line (ε : ℝ) (x : Vec) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => matrixEdge ε i (x,t)) (velocity ε x i) 0 := by
  simpa only [smul_zero,add_zero] using moving_edge ε x 0 i

theorem edge_one (ε : ℝ) (x : Vec) (i : Fin 4) : matrixEdge ε i (x,0) = 1 :=
  congrArg Units.val (edge_zero ε x i)

theorem covariant_bracket (ε : ℝ) {v : Vec → Fiber} (h : ContDiff ℝ 2 v) (i : Fin 4) (x : Vec) :
    covariant ε v i x = fderiv ℝ v x (e i) + bracket (velocity ε x i) (v x) := by
  have d : HasDerivAt (fun t : ℝ => v (x+t • e i)) (fderiv ℝ v x (e i)) 0 := by
    have k : HasDerivAt (fun t : ℝ => x + t • e i) (e i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e i)).const_add x
    simpa only [zero_smul,add_zero] using
      ((h.differentiable (by norm_num)) (x+(0:ℝ) • e i)).hasFDerivAt.comp_hasDerivAt 0 k
  have a := turn_derivative (edge_line ε x i) (edge_one ε x i) (velocity_skew ε x i) d
  simp only [zero_smul,add_zero] at a
  refine (parallel_derivative ε h i x).unique ?_
  convert a using 2
  exact (turn_rotate _ _).symm

theorem turn_inner (ε : ℝ) (x : Vec) (i : Fin 4) (t : ℝ) (u v : Fiber) :
    ⟪turn (matrixEdge ε i (x,t)) u,turn (matrixEdge ε i (x,t)) v⟫_ℂ = ⟪u,v⟫_ℂ := by
  have a (w : Fiber) : turn (matrixEdge ε i (x,t)) w =
      fiberAct (special (edge ε t x i) (edge_SU _ _ _ _)) w :=
    (turn_rotate _ _).trans (rotate_actual _ _ _)
  rw [a,a,LinearIsometry.inner_map_map]

theorem bracket_skew (ε : ℝ) (x : Vec) (i : Fin 4) (u v : Fiber) :
    ⟪bracket (velocity ε x i) u,v⟫_ℂ = -⟪u,bracket (velocity ε x i) v⟫_ℂ := by
  have a (w : Fiber) := turn_derivative (edge_line ε x i) (edge_one ε x i) (velocity_skew ε x i)
    (hasDerivAt_const (0:ℝ) w)
  have o (w : Fiber) : turn (matrixEdge ε i (x,0)) w = w := by
    rw [turn_rotate]
    exact (rotate_actual _ (edge_SU ε 0 x i) w).trans (by
      have b : special (edge ε 0 x i) (edge_SU _ _ _ _) = (1:SU2) := by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg Units.val (edge_zero ε x i)
      rw [b,fiber_one])
  have b := (a u).inner ℂ (a v)
  simp only [turn_inner,o,zero_add] at b
  have c := b.unique (hasDerivAt_const (0:ℝ) ⟪u,v⟫_ℂ)
  rw [add_comm] at c
  exact eq_neg_of_add_eq_zero_left c

/-- One gamma matrix on every color. -/
def gammaFiber (i : Fin 4) : Fiber →L[ℂ] Fiber :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => asSite.symm fun j => (asSite.symm (gammaSpin i *ᵥ asSite (v j)) : Spin)
      map_add' := fun u v => by
        apply PiLp.ext; intro j
        change (asSite.symm (gammaSpin i *ᵥ asSite (u j + v j)) : Spin) = _
        rw [map_add,mulVec_add,map_add]; rfl
      map_smul' := fun c v => by
        apply PiLp.ext; intro j
        change (asSite.symm (gammaSpin i *ᵥ asSite (c • v j)) : Spin) = _
        rw [map_smul,mulVec_smul,map_smul]; rfl }

theorem gammaFiber_apply (i : Fin 4) (v : Fiber) (j : Fin 3) :
    gammaFiber i v j = asSite.symm (gammaSpin i *ᵥ asSite (v j)) := rfl

theorem gamma_entry (i : Fin 4) (v : Fiber) (j : Fin 3) (a : Fin 4) :
    gammaFiber i v j a = (gammaSpin i *ᵥ (fun b => v j b)) a := rfl

theorem gamma_square (i : Fin 4) (v : Fiber) : gammaFiber i (gammaFiber i v) = v := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro a
  change (gammaSpin i *ᵥ (gammaSpin i *ᵥ (fun b => v j b))) a = _
  rw [mulVec_mulVec,gamma_sq,one_mulVec]

theorem gamma_anti {i k : Fin 4} (h : i ≠ k) (v : Fiber) :
    gammaFiber i (gammaFiber k v) = -gammaFiber k (gammaFiber i v) := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro a
  change (gammaSpin i *ᵥ (gammaSpin k *ᵥ (fun b => v j b))) a =
    -(gammaSpin k *ᵥ (gammaSpin i *ᵥ (fun b => v j b))) a
  rw [mulVec_mulVec,mulVec_mulVec,gamma_cliff i k h,neg_mulVec,Pi.neg_apply]

theorem gamma_inner (i : Fin 4) (u v : Fiber) :
    ⟪gammaFiber i u,v⟫_ℂ = ⟪u,gammaFiber i v⟫_ℂ := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have s (a b : Fin 4) : (starRingEnd ℂ) (gammaSpin i a b) = gammaSpin i b a :=
    congrFun (congrFun (gamma_star i) b) a
  simp only [gamma_entry,mulVec,dotProduct,RCLike.inner_apply,map_sum,map_mul,s,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem gamma_color (i : Fin 4) (c : Fin 3 → Fin 3 → ℝ) (v : Fiber) :
    gammaFiber i (colorMap c v) = colorMap c (gammaFiber i v) := by
  apply PiLp.ext; intro j
  rw [colorMap_apply]
  simp only [gammaFiber_apply,colorMap_apply,map_sum,map_smul]
  rw [show (gammaSpin i *ᵥ ∑ k, (c j k:ℂ) • asSite (v k)) =
    ∑ k, (c j k:ℂ) • (gammaSpin i *ᵥ asSite (v k)) by
      change (gammaSpin i).mulVecLin (∑ k, (c j k:ℂ) • asSite (v k)) = _
      rw [map_sum]
      simp only [map_smul]
      rfl]
  simp only [map_sum,map_smul]

theorem gamma_fiber (i : Fin 4) (u : U) (h : SU u) (v : Fiber) :
    gammaFiber i (fiberAct (special u h) v) = fiberAct (special u h) (gammaFiber i v) := by
  rw [← rotate_actual,← rotate_actual,← turn_rotate,← turn_rotate]
  exact gamma_color _ _ _

/-- The Dirac operator on the fiber, equal to `continuumDirac`. -/
def slashRead (ε : ℝ) (f : Vec → Fiber) (x : Vec) : Fiber :=
  ∑ i, gammaFiber i (covariant ε f i x)

theorem slash_physical (ε : ℝ) (f : Vec → Fiber) (x : Vec) :
    slashRead ε f x = asSite.symm fun j => physicalSlash j (fun i => covariant ε f i x) := by
  apply PiLp.ext; intro j
  have s (g : Fin 4 → Fiber) : (∑ i, g i) j = ∑ i, g i j := by
    simp only [Fin.sum_univ_four,PiLp.add_apply]
  exact (s _).trans (Finset.sum_congr rfl fun i _ => gammaFiber_apply _ _ _)

def zeroOrder (ε : ℝ) (x : Vec) : Fiber →L[ℂ] Fiber :=
  ∑ i, (gammaFiber i).comp (bracket (velocity ε x i))

theorem slash_symbol (ε : ℝ) {f : Vec → Fiber} (h : ContDiff ℝ 2 f) (x : Vec) :
    slashRead ε f x = (∑ i, gammaFiber i (fderiv ℝ f x (e i))) + zeroOrder ε x (f x) := by
  simp only [slashRead,covariant_bracket ε h,map_add,Finset.sum_add_distrib,zeroOrder,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]

theorem zero_skew (ε : ℝ) (x : Vec) (u v : Fiber) :
    ⟪zeroOrder ε x u,v⟫_ℂ = -⟪u,zeroOrder ε x v⟫_ℂ := by
  simp only [zeroOrder,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    sum_inner,inner_sum,gamma_inner,bracket_skew]
  rw [Finset.sum_neg_distrib]
  simp only [bracket,gamma_color]

theorem reflected_smooth : ContDiff ℝ ∞ reflected := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_apply ℝ ℝ (0:Fin 4)
  · exact contDiff_apply ℝ ℝ (1:Fin 4)
  · exact (contDiff_apply ℝ ℝ (2:Fin 4)).neg
  · exact contDiff_apply ℝ ℝ (3:Fin 4)

def entryMap : ℂ × ℂ × ℂ →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !![p.1,p.2.1;p.2.2,-p.1]
      map_add' := fun p q => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
      map_smul' := fun c p => by
        ext i j; fin_cases i <;> fin_cases j <;> simp }

theorem velocity_smooth (ε : ℝ) (i : Fin 4) : ContDiff ℝ ∞ (fun x => velocity ε x i) := by
  have a : ContDiff ℝ ∞ (fun x : Vec => ((edgeAngle x i:ℝ):ℂ)) := by
    refine Complex.ofRealCLM.contDiff.comp ?_
    exact contDiff_const.mul (((contDiff_apply ℝ ℝ (0:Fin 4)).mul contDiff_const).sub
      ((contDiff_const.mul (contDiff_apply ℝ ℝ (2:Fin 4))).mul contDiff_const))
  have b : ContDiff ℝ ∞ (fun x : Vec => chargeEntry ε 1 x i) :=
    contDiff_const.mul (perturb_smooth.comp reflected_smooth)
  have c : ContDiff ℝ ∞ (fun x : Vec => (starRingEnd ℂ) (chargeEntry ε 1 x i)) :=
    Complex.conjCLE.contDiff.comp b
  have l : (fun x => velocity ε x i) = fun x => entryMap
      (Complex.I*edgeAngle x i,2*chargeEntry ε 1 x i,-2*(starRingEnd ℂ) (chargeEntry ε 1 x i)) := by
    funext x
    ext j k
    fin_cases j <;> fin_cases k <;> simp [velocity,entryMap]
  rw [l]
  exact entryMap.contDiff.comp
    ((contDiff_const.mul a).prodMk ((contDiff_const.mul b).prodMk (contDiff_const.mul c)))

theorem zero_smooth (ε : ℝ) : ContDiff ℝ ∞ (zeroOrder ε) :=
  ContDiff.sum fun i _ => comp_smooth (gammaFiber i) (bracket_smooth (velocity_smooth ε i))

end XuGap.MagneticKernel
end
#print axioms XuGap.MagneticKernel.slash_symbol
#print axioms XuGap.MagneticKernel.zero_skew
#print axioms XuGap.MagneticKernel.zero_smooth
