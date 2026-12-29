import DiracSymbol

/-! # Twisted periodization of small tests and extension of a cell field -/
noncomputable section
namespace XuGap.MagneticKernel
open XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ContDiff Manifold Topology
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Set Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (SU2 colorBasis)
open XuGap.MagneticSpin947 (Spin)

/-- The adjoint transition attached to a lattice shift. -/
def twist (k : Shift) (x : Vec) : Fiber →ₗᵢ[ℂ] Fiber := fiberAct (twistRead k x)

theorem twist_turn (k : Shift) (x : Vec) (v : Fiber) : twist k x v = turn (MagneticGrid.rotation k x : Mat) v :=
  ((turn_rotate _ _).trans (rotate_actual _ _ _)).symm

theorem turn_neg (A : Mat) : turn (-A) = turn A := by
  simp only [turn,star_neg,neg_mul,mul_neg,neg_neg]

theorem turn_central (z : ℤ) (W : U) (v : Fiber) :
    turn ((centralMinus^z*W : U) : Mat) v = turn (W : Mat) v := by
  have c : centralMinus^z = 1 ∨ centralMinus^z = centralMinus := by
    rcases Int.even_or_odd' z with ⟨n,h | h⟩
    · left
      rw [h,_root_.zpow_mul]
      have a : centralMinus^(2:ℤ) = 1 := by exact_mod_cast centralMinus_sq
      rw [a,_root_.one_zpow]
    · right
      rw [h,_root_.zpow_add,_root_.zpow_mul,zpow_one]
      have a : centralMinus^(2:ℤ) = 1 := by exact_mod_cast centralMinus_sq
      rw [a,_root_.one_zpow,one_mul]
  rcases c with h | h
  · rw [h,one_mul]
  · rw [h]
    have a : ((centralMinus*W : U) : Mat) = -(W:Mat) := by
      rw [Units.val_mul]
      change (-1:Mat)*(W:Mat) = _
      rw [neg_one_mul]
    rw [a,turn_neg]

theorem twist_cocycle (k l : Shift) (x : Vec) (v : Fiber) :
    twist k (shiftVec l x) (twist l x v) = twist (k+l) x v := by
  have a : twist k (shiftVec l x) (twist l x v) =
      turn ((MagneticGrid.rotation k (shiftVec l x)*MagneticGrid.rotation l x : U) : Mat) v := by
    have b : twist k (shiftVec l x) (twist l x v) =
        fiberAct (twistRead k (shiftVec l x)*twistRead l x) v := (fiber_mul _ _ _).symm
    have c : twistRead k (shiftVec l x)*twistRead l x =
        special (MagneticGrid.rotation k (shiftVec l x)*MagneticGrid.rotation l x) (SU_mul (Omega_SU _ _) (Omega_SU _ _)) := by
      apply link_inj
      rw [unitary_product,twistRead,twistRead,special_unit,special_unit,special_unit]
    rw [b,c,turn_rotate,rotate_actual]
  have w : winding (k+l) = winding k+winding l := by
    funext j
    fin_cases j <;> simp [winding,add_comm]
  rw [a,twist_turn,MagneticGrid.rotation,MagneticGrid.rotation,MagneticGrid.rotation,shift_reflect,Omega_cocycle,turn_central,w]

theorem twist_zero (x : Vec) (v : Fiber) : twist 0 x v = v := by
  have a := twist_cocycle 0 0 x v
  rw [add_zero] at a
  exact (twist 0 (shiftVec 0 x)).injective (a.trans (by
    rw [show shiftVec 0 x = x by ext l; simp [shiftVec]]))

def diagonalMap : ℂ × ℂ →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !![p.1,0;0,p.2]
      map_add' := fun p q => by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun c p => by
        ext i j; fin_cases i <;> fin_cases j <;> simp }

theorem turn_field {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ∞} {A : X → V →L[ℂ] V} {f : X → V}
    (a : ContDiff ℝ n A) (h : ContDiff ℝ n f) : ContDiff ℝ n (fun x => A x (f x)) :=
  (((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff).comp a).clm_apply h

theorem rotation_smooth (k : Shift) : ContDiff ℝ ∞ (fun x => (MagneticGrid.rotation k x : Mat)) := by
  have t : ContDiff ℝ ∞ (fun x : Vec => ((theta (winding k) (reflected x):ℝ):ℂ)) := by
    refine Complex.ofRealCLM.contDiff.comp ?_
    have a (i : Fin 4) : ContDiff ℝ ∞ (fun x : Vec => reflected x i) :=
      (contDiff_apply ℝ ℝ i).comp reflected_smooth
    exact contDiff_const.mul ((contDiff_const.mul (a 1)).add (contDiff_const.mul (a 3)))
  have l : (fun x => (MagneticGrid.rotation k x : Mat)) = fun x => diagonalMap
      (Complex.exp (Complex.I*((theta (winding k) (reflected x):ℝ):ℂ)),
       Complex.exp (-Complex.I*((theta (winding k) (reflected x):ℝ):ℂ))) := by
    funext x
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [MagneticGrid.rotation,Omega,diagonalU,diagonalRotation,diagonalMap,Matrix.diagonal]
  rw [l]
  exact diagonalMap.contDiff.comp ((contDiff_const.mul t).cexp.prodMk (contDiff_const.mul t).cexp)

theorem twist_smooth (k : Shift) {n : ℕ∞} {f : Vec → Fiber} (h : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => twist k x (f x)) := by
  simp only [twist_turn]
  exact turn_field ((turn_smooth (rotation_smooth k)).of_le (by exact_mod_cast le_top)) h

theorem periodic_shift {v : Vec → Fiber} (p : ∀ x i, v (x+e i) = twist (axisWinding i) x (v x)) :
    periodicColor v := p

theorem axis_shift (x : Vec) (i : Fin 4) : shiftVec (axisWinding i) x = x+e i := by
  funext l
  simp [axisWinding,shiftVec,e,Pi.single_apply]

/-- The integer shift as a real vector. -/
def real (k : Shift) : Vec := fun i => (k i:ℝ)

theorem real_zero : real 0 = 0 := by
  funext i; simp [real]

theorem shift_real (k : Shift) (x : Vec) : shiftVec k (x-real k) = x := by
  funext i; simp [shiftVec,real]

theorem real_norm {k : Shift} (h : k ≠ 0) : 1 ≤ ‖real k‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (norm_le_pi_norm (real k) i)
  rw [real,Real.norm_eq_abs,← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hi

/-- The twisted sum of all translates. -/
def periodize (f : Vec → Fiber) (x : Vec) : Fiber :=
  ∑ᶠ k : Shift, twist k (x-real k) (f (x-real k))

variable {f : Vec → Fiber} {y : Vec}

theorem small_support (s : Function.support f ⊆ Metric.ball y (1/4)) {k : Shift} {x : Vec}
    (h : twist k (x-real k) (f (x-real k)) ≠ 0) : ‖x-real k-y‖ < 1/4 := by
  have a : f (x-real k) ≠ 0 := fun z => h (by rw [z,map_zero])
  exact mem_ball_iff_norm.mp (s a)

theorem translate_finite (s : Function.support f ⊆ Metric.ball y (1/4)) :
    LocallyFinite fun k : Shift => Function.support fun x => twist k (x-real k) (f (x-real k)) := by
  intro x
  refine ⟨Metric.ball x (1/8),Metric.ball_mem_nhds _ (by norm_num),Set.Subsingleton.finite ?_⟩
  rintro k ⟨u,hu,ku⟩ l ⟨w,hw,lw⟩
  by_contra n
  have a := small_support s hu
  have b := small_support s hw
  have c := real_norm (sub_ne_zero.mpr n)
  have d : real (k-l) = (u-x)-(w-x)-((u-real k-y)-(w-real l-y)) := by
    funext i; simp [real]; ring
  have e1 : ‖u-x‖ < 1/8 := mem_ball_iff_norm.mp ku
  have e2 : ‖w-x‖ < 1/8 := mem_ball_iff_norm.mp lw
  rw [d] at c
  have g := (norm_sub_le ((u-x)-(w-x)) ((u-real k-y)-(w-real l-y))).trans
    (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  linarith

theorem periodize_smooth (s : Function.support f ⊆ Metric.ball y (1/4)) {n : ℕ∞} (h : ContDiff ℝ n f) :
    ContDiff ℝ n (periodize f) := by
  rw [← contMDiff_iff_contDiff]
  refine contMDiff_finsum (fun k => ?_) (translate_finite s)
  rw [contMDiff_iff_contDiff]
  exact (twist_smooth k h).comp (contDiff_id.sub contDiff_const)

theorem periodize_color (f : Vec → Fiber) : periodicColor (periodize f) := by
  refine periodic_shift fun x i => ?_
  have a (k : Shift) : twist (axisWinding i+k) (x+e i-real (axisWinding i+k))
      (f (x+e i-real (axisWinding i+k))) =
      twist (axisWinding i) x (twist k (x-real k) (f (x-real k))) := by
    have b : x+e i-real (axisWinding i+k) = x-real k := by
      funext l
      simp [real,axisWinding,e,Pi.single_apply]
      split_ifs <;> ring
    rw [b,← twist_cocycle,shift_real]
  rw [periodize,← finsum_comp_equiv (Equiv.addLeft (axisWinding i))]
  simp only [Equiv.coe_addLeft,a]
  exact (AddMonoidHom.map_finsum_of_injective
    (twist (axisWinding i) x).toLinearMap.toAddMonoidHom (twist (axisWinding i) x).injective _).symm

theorem periodize_near (s : Function.support f ⊆ Metric.ball y (1/4)) {x : Vec} (h : ‖x-y‖ ≤ 1/2) :
    periodize f =ᶠ[𝓝 x] f := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ) < 1/8)] with u hu
  have b : ‖u-x‖ < 1/8 := mem_ball_iff_norm.mp hu
  rw [periodize,finsum_eq_single _ 0]
  · rw [twist_zero,real_zero,sub_zero]
  intro k hk
  by_contra n
  have a := small_support s n
  have c := real_norm hk
  have d : real k = (u-x)+(x-y)-(u-real k-y) := by abel
  rw [d] at c
  have g := (norm_sub_le ((u-x)+(x-y)) (u-real k-y)).trans
    (add_le_add_right (norm_add_le _ _) _)
  linarith

/-- The integer part of a point of the cover. -/
def cellPart (x : Vec) : Shift := fun i => ⌊x i⌋

/-- The twisted extension of a field given on the unit cell. -/
def extend (g : Vec → Fiber) (x : Vec) : Fiber :=
  twist (cellPart x) (x-real (cellPart x)) (g (x-real (cellPart x)))

theorem extend_color (g : Vec → Fiber) : periodicColor (extend g) := by
  refine periodic_shift fun x i => ?_
  have a : cellPart (x+e i) = axisWinding i+cellPart x := by
    funext l
    simp only [cellPart,Pi.add_apply,e,axisWinding,Pi.single_apply]
    split_ifs
    · rw [Int.floor_add_one,add_comm]
    · rw [add_zero,zero_add]
  have b : x+e i-real (axisWinding i+cellPart x) = x-real (cellPart x) := by
    funext l
    simp [real,axisWinding,e,Pi.single_apply]
    split_ifs <;> ring
  rw [extend,a,b,← twist_cocycle,shift_real]
  rfl

theorem extend_cell (g : Vec → Fiber) {x : Vec} (h : x ∈ univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1) :
    extend g x = g x := by
  have a : cellPart x = 0 := by
    funext i
    exact Int.floor_eq_zero_iff.mpr (h i (mem_univ i))
  rw [extend,a,twist_zero,real_zero,sub_zero]

theorem extend_measurable {g : Vec → Fiber} (h : StronglyMeasurable g) :
    StronglyMeasurable (extend g) := by
  letI : MeasurableSpace Fiber := borel Fiber
  haveI : BorelSpace Fiber := ⟨rfl⟩
  have m : Measurable (fun p : Vec × Shift => twist p.2 p.1 (g p.1)) := by
    refine measurable_from_prod_countable fun k => ?_
    simp only [twist_turn]
    have b : Continuous (fun p : (Fiber →L[ℂ] Fiber) × Fiber => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact (b.comp_stronglyMeasurable
      ((turn_smooth (rotation_smooth k)).continuous.stronglyMeasurable.prodMk h)).measurable
  have c : Measurable cellPart := measurable_pi_lambda _ fun i =>
    Int.measurable_floor.comp (measurable_pi_apply i)
  have r : Measurable real := measurable_pi_lambda _ fun i =>
    measurable_from_top.comp (measurable_pi_apply i)
  exact (m.comp ((measurable_id.sub (r.comp c)).prodMk c)).stronglyMeasurable

end XuGap.MagneticKernel
end
#print axioms XuGap.MagneticKernel.periodize_smooth
#print axioms XuGap.MagneticKernel.periodize_color
#print axioms XuGap.MagneticKernel.periodize_near
#print axioms XuGap.MagneticKernel.extend_color
#print axioms XuGap.MagneticKernel.extend_measurable
