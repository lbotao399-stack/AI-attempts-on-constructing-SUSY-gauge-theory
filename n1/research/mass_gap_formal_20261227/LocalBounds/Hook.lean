import XuGap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Data.Matrix.Notation

/-!
Xu v2, Appendix E.1, in signature (+---). All test tensor slots are
contravariant. D is the lower partial derivative, U the raised one.
All field identities are weak identities tested on a fixed local word.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff ENat InnerProductSpace
namespace XuGap

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

namespace Hook

abbrev I := Fin 4
abbrev X := I → ℝ
def e (i : I) : X := Pi.single i 1

def smooth : Subalgebra ℝ (X → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := by
    intro f h hf hh
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ h from hh)
  mul_mem' := by
    intro f h hf hh
    exact (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ h from hh)
  algebraMap_mem' := fun c => (show ContDiff ℝ ∞ (fun _ : X => c) from contDiff_const)

def S := ↥smooth
instance : CommRing S := inferInstanceAs (CommRing ↥smooth)
instance : Algebra ℝ S := inferInstanceAs (Algebra ℝ ↥smooth)
def S.val (f : S) : X → ℝ := (show ↥smooth from f).val
def mk (f : X → ℝ) (h : ContDiff ℝ ∞ f) : S := (⟨f,h⟩ : ↥smooth)

def ev (x : X) : S →ₐ[ℝ] ℝ where
  toFun f := f.val x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem extS {f g : S} (h : ∀ x, ev x f = ev x g) : f = g :=
  @Subtype.ext (X → ℝ) (fun u => u ∈ smooth) f g (funext h)

private theorem cd (f : S) : ContDiff ℝ ∞ f.val := (show ↥smooth from f).property
private theorem dif (f : S) : Differentiable ℝ f.val := (cd f).differentiable (by simp)

def D (i : I) : S →ₗ[ℝ] S where
  toFun f := mk (fun x => fderiv ℝ f.val x (e i)) (
    ((cd f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  map_add' f g := by
    apply extS; intro x
    change fderiv ℝ (fun x => f.val x + g.val x) x (e i) = _
    rw [fderiv_add (dif f x) (dif g x)]
    rfl
  map_smul' c f := by
    apply extS; intro x
    change fderiv ℝ (fun x => c • f.val x) x (e i) = _
    rw [fderiv_const_smul (dif f x)]
    rfl

private theorem D_mul (i : I) (f g : S) :
    D i (f * g) = D i f * g + f * D i g := by
  apply extS; intro x
  change fderiv ℝ (fun x => f.val x * g.val x) x (e i) =
    fderiv ℝ f.val x (e i) * g.val x + f.val x * fderiv ℝ g.val x (e i)
  rw [fderiv_mul (dif f x) (dif g x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem D_comm (i j : I) (f : S) : D i (D j f) = D j (D i f) := by
  apply extS; intro x
  have hd := ((cd f).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h (k l : I) : ev x (D k (D l f)) =
      fderiv ℝ (fderiv ℝ f.val) x (e k) (e l) := by
    change fderiv ℝ (fun y => fderiv ℝ f.val y (e l)) x (e k) = _
    rw [fderiv_clm_apply hd (differentiableAt_const (e l))]
    simp
  rw [h,h]
  exact (cd f).contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)) _ _

def sg (i : I) : ℝ := if i = 0 then 1 else -1
def g (i j : I) : ℝ := if i = j then sg i else 0
def U (i : I) : S →ₗ[ℝ] S where
  toFun f := sg i • D i f
  map_add' := by intros; rw [map_add,smul_add]
  map_smul' := by intros; rw [map_smul,smul_comm]; rfl

private theorem Ueq (i : I) (f : S) : U i f = sg i • D i f := rfl

private theorem sg_sq (i : I) : sg i * sg i = 1 := by
  unfold sg; split <;> norm_num

private theorem g_symm (i j : I) : g i j = g j i := by
  by_cases h : i = j
  · rw [h]
  · simp [g,h,Ne.symm h]

private theorem DU (i j : I) (f : S) : D i (U j f) = U j (D i f) := by
  simp only [Ueq,map_smul,D_comm i j]

private theorem UU (i j : I) (f : S) : U i (U j f) = U j (U i f) := by
  simp only [Ueq,map_smul,D_comm i j]
  rw [smul_comm]

private theorem U_mul (i : I) (f h : S) :
    U i (f * h) = U i f * h + f * U i h := by
  simp only [Ueq,D_mul,smul_add,smul_mul_assoc,mul_smul_comm]

def B (v : I → S) (i j : I) := U i (v j) - U j (v i)
def w (v : I → S) (j : I) := ∑ i, D i (B v i j)
def C (v : I → S) (i j k : I) :=
  (1/2:ℝ) • ((3:ℝ) • U k (B v i j) - g i k • w v j + g j k • w v i)

private theorem skewB (v : I → S) (i j : I) : B v i j = -B v j i := by
  simp [B]

end Hook
open Hook

theorem Hook.closedB (v : I → S) (i j k : I) :
    U k (B v i j) + U i (B v j k) + U j (B v k i) = 0 := by
  simp only [B,map_sub]
  rw [UU k i,UU k j,UU i j]
  abel

private theorem Hook.swap_zero {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (F : I → I → Y) (h : ∀ i j, F i j = -F j i) :
    ∑ i, ∑ j, F i j = 0 := by
  apply (neg_eq_self ℝ Y).mp
  calc
    _ = ∑ i, ∑ j, -F i j := by simp only [Finset.sum_neg_distrib]
    _ = ∑ i, ∑ j, F j i :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (h j i).symm
    _ = _ := Finset.sum_comm

private theorem Hook.divW (v : I → S) : ∑ j, D j (w v j) = 0 := by
  simp only [w,map_sum]
  apply swap_zero
  intro i j
  rw [D_comm i j,skewB v j i,map_neg,map_neg]

private theorem Hook.metric_sum (k : I) (f : I → S) :
    ∑ i, g i k • f i = sg k • f k := by
  simp [g,ite_smul]

theorem Hook.divFirst (v : I → S) (j k : I) :
    ∑ i, D i (C v i j k) = U k (w v j) := by
  simp only [C,map_smul,map_add,map_sub,DU,← Finset.smul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [metric_sum,divW,smul_zero,← map_sum]
  change (1/2:ℝ) • ((3:ℝ) • U k (w v j) - U k (w v j) + 0) = _
  module


theorem Hook.waveB (v : I → S) (i j : I) :
    ∑ k, D k (U k (B v i j)) = U i (w v j) - U j (w v i) := by
  simp only [w,map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← DU,← DU,← map_sub]
  apply congrArg (D k)
  have h := closedB v i j k
  rw [skewB v j k,map_neg] at h
  rw [← sub_eq_zero]
  convert h using 1
  abel

theorem Hook.divLast (v : I → S) (i j : I) :
    ∑ k, D k (C v i j k) = U i (w v j) - U j (w v i) := by
  simp only [C,map_smul,map_add,map_sub,← Finset.smul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp_rw [g_symm i, g_symm j]
  rw [metric_sum,metric_sum,waveB,← Ueq,← Ueq]
  module

theorem Hook.skewC (v : I → S) (i j k : I) : C v i j k = -C v j i k := by
  unfold C
  rw [skewB v j i,map_neg]
  module

theorem Hook.cyclicC (v : I → S) (i j k : I) :
    C v i j k + C v j k i + C v k i j = 0 := by
  unfold C
  rw [g_symm j i,g_symm k i,g_symm k j]
  calc
    _ = (3/2:ℝ) • (U k (B v i j) + U i (B v j k) + U j (B v k i)) := by module
    _ = 0 := by rw [closedB,smul_zero]

theorem Hook.traceC (v : I → S) (j : I) : ∑ i, sg i • C v i j i = 0 := by
  have term (i : I) : sg i • C v i j i =
      (1/2:ℝ) • ((3:ℝ) • D i (B v i j) - w v j + if i = j then w v i else 0) := by
    rw [C,Ueq,smul_comm (sg i),smul_add,smul_sub,smul_comm (sg i) (3:ℝ),
      smul_smul (sg i) (sg i),sg_sq,one_smul]
    by_cases h : i = j
    · subst j; simp [g,smul_smul,sg_sq]
    · simp [g,h,Ne.symm h,smul_smul,sg_sq]
  simp_rw [term]
  rw [← Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.smul_sum,Finset.sum_const,Finset.sum_ite_eq']
  simp only [Finset.mem_univ,if_true,Finset.card_univ,Fintype.card_fin]
  unfold w
  module

abbrev Hook.Tensor := I → I → I → S

def Hook.alt (f : Tensor) : Tensor :=
  fun i j k => (1/2 : ℝ) • (f i j k - f j i k)

def Hook.tr (f : Tensor) (j : I) := ∑ i, sg i • f i j i

/-- Transpose of the projection on covariant fields. Remove the three-form
and the metric trace of the antisymmetrized test, each with factor 1/3. -/
def Hook.project (f : Tensor) : Tensor := fun i j k =>
  let b := alt f
  b i j k - (1/3 : ℝ) • (b i j k + b j k i + b k i j) -
    (1/3 : ℝ) • (g i k • tr b j - g j k • tr b i)

def Hook.weighted (u : S) (v : I → S) : Tensor := fun i j k => u * C v i j k

theorem Hook.projected (u : S) (v : I → S) : project (weighted u v) = weighted u v := by
  have ha : alt (weighted u v) = weighted u v := by
    funext i j k
    simp only [alt,weighted,skewC v j i k,mul_neg]
    module
  have ht (j : I) : tr (weighted u v) j = 0 := by
    simp only [tr,weighted,← mul_smul_comm,← Finset.mul_sum,traceC,mul_zero]
  funext i j k
  simp only [project,ha,ht,smul_zero,sub_self,sub_zero,weighted,← mul_add,cyclicC,mul_zero]

def Hook.xcoord (i : I) : S := mk (fun x => x i) (contDiff_apply ℝ ℝ i)
def Hook.quad : S := ∑ i, sg i • (xcoord i * xcoord i)
def Hook.V (a : X) (t : S) (j : I) : S := (a j / 6) • (quad * t)

private theorem Hook.D_coord (i j : I) :
    D i (xcoord j) = if i = j then 1 else 0 := by
  apply extS; intro x
  change fderiv ℝ (fun y : X => y j) x (e i) = _
  rw [(hasFDerivAt_apply j x).fderiv]
  simp [e,Pi.single_apply,eq_comm,apply_ite (ev x)]

private theorem Hook.U_quad (i : I) : U i quad = (2:ℝ) • xcoord i := by
  rw [Ueq,quad,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,D_mul,D_coord,if_pos rfl,one_mul,mul_one,smul_smul,sg_sq,one_smul]
    module
  · intro j _ h
    simp [D_mul,D_coord,h.symm]
  · simp

theorem Hook.plateauB (a : X) (i j : I) :
    B (V a 1) i j = (a j/3) • xcoord i - (a i/3) • xcoord j := by
  simp only [B,V,mul_one,map_smul,U_quad]
  module

theorem Hook.plateauW (a : X) (j : I) : w (V a 1) j = a j • (1:S) := by
  have h (i : I) : D i (B (V a 1) i j) =
      (a j/3) • (1:S) - (if i = j then (a i/3) • (1:S) else 0) := by
    rw [plateauB,map_sub,map_smul,map_smul,D_coord,D_coord,if_pos rfl]
    split <;> simp
  simp only [w,h,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Finset.card_univ,Fintype.card_fin]
  module

theorem Hook.plateauC (a : X) (i j k : I) : C (V a 1) i j k = 0 := by
  have h (l : I) : U k (xcoord l) = g l k • (1:S) := by
    rw [Ueq,D_coord,g_symm l k]
    by_cases h : k = l <;> simp [g,h]
  simp only [C,plateauB,plateauW,map_smul,map_sub,h]
  module


/-- Equality in a neighborhood permits unrestricted differentiation. -/
def Hook.Near (x : X) (f h : S) : Prop := f.val =ᶠ[𝓝 x] h.val

private theorem Hook.Near.atPoint {x : X} {f h : S} (a : Near x f h) : ev x f = ev x h :=
  Filter.EventuallyEq.eq_of_nhds a

private theorem Hook.Near.diff {x : X} {f h : S} (a : Near x f h) (i : I) :
    Near x (D i f) (D i h) := by
  have d := Filter.EventuallyEq.fderiv (𝕜 := ℝ) a
  exact d.mono fun _ he => congrArg (fun l : X →L[ℝ] ℝ => l (e i)) he

private theorem Hook.Near.scaled {x : X} {f h : S} (a : Near x f h) (c : ℝ) :
    Near x (c • f) (c • h) := (show f.val =ᶠ[𝓝 x] h.val from a).const_smul c

private theorem Hook.Near.minus {x : X} {f h a b : S} (u : Near x f h) (v : Near x a b) :
    Near x (f - a) (h - b) := Filter.EventuallyEq.sub u v

private theorem Hook.Near.plus {x : X} {f h a b : S} (u : Near x f h) (v : Near x a b) :
    Near x (f + a) (h + b) := Filter.EventuallyEq.add u v

private theorem Hook.nearB {x : X} {v v' : I → S} (h : ∀ i, Near x (v i) (v' i)) (i j : I) :
    Near x (B v i j) (B v' i j) :=
  (((h j).diff i).scaled (sg i)).minus (((h i).diff j).scaled (sg j))

private theorem Hook.nearW {x : X} {v v' : I → S} (h : ∀ i, Near x (v i) (v' i)) (j : I) :
    Near x (w v j) (w v' j) := by
  have all : ∀ᶠ y in 𝓝 x, ∀ i, ev y (D i (B v i j)) = ev y (D i (B v' i j)) :=
    eventually_all.mpr fun i => (nearB h i j).diff i
  filter_upwards [all] with y hy
  change ev y (w v j) = ev y (w v' j)
  simp only [w,map_sum,hy]

private theorem Hook.nearC {x : X} {v v' : I → S} (h : ∀ i, Near x (v i) (v' i)) (i j k : I) :
    Near x (C v i j k) (C v' i j k) :=
  ((((((nearB h i j).diff k).scaled (sg k)).scaled 3).minus ((nearW h j).scaled (g i k))).plus
    ((nearW h i).scaled (g j k))).scaled (1/2)

def Hook.step (t : ℝ) := Real.smoothTransition ((t+1)/2)
def Hook.gate (R t : ℝ) := step (R⁻¹*t)

private theorem Hook.smoothGate (R : ℝ) : ContDiff ℝ ∞ (gate R) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).add contDiff_const).div_const 2)

def Hook.θ (R : ℝ) : S :=
  mk (fun x => gate R (x 0)) ((smoothGate R).comp (contDiff_apply ℝ ℝ 0))

private theorem Hook.past {R t : ℝ} (hr : 0 < R) (h : t ≤ -R) : gate R t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have a := mul_le_mul_of_nonneg_left h (inv_pos.mpr hr).le
  rw [mul_neg,inv_mul_cancel₀ hr.ne'] at a
  linarith

private theorem Hook.future {R t : ℝ} (hr : 0 < R) (h : R ≤ t) : gate R t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have a := mul_le_mul_of_nonneg_left h (inv_pos.mpr hr).le
  rw [inv_mul_cancel₀ hr.ne'] at a
  linarith

private theorem Hook.plateau {R : ℝ} (hr : 0 < R) {x : X} (hx : R < |x 0|) :
    ∃ c : ℝ, Near x (θ R) (c • (1:S)) := by
  rcases lt_abs.mp hx with h | h
  · refine ⟨1,?_⟩
    filter_upwards [(continuous_apply (0:I) : Continuous (fun x : X => x 0)).continuousAt
      (lt_mem_nhds h)] with y hy
    change gate R (y 0) = (1:ℝ) • (1:ℝ)
    rw [future hr (le_of_lt hy),one_smul]
  · refine ⟨0,?_⟩
    have t : x 0 < -R := by linarith
    filter_upwards [(continuous_apply (0:I) : Continuous (fun x : X => x 0)).continuousAt
      (gt_mem_nhds t)] with y hy
    change gate R (y 0) = (0:ℝ) • (1:ℝ)
    rw [past hr (le_of_lt hy),zero_smul]

private theorem Hook.localV {x : X} {R c : ℝ} (h : Near x (θ R) (c • (1:S))) (a : X) (j : I) :
    Near x (V a (θ R) j) (V (c • a) 1 j) := by
  unfold Near at *
  filter_upwards [h] with y hy
  change ev y (θ R) = ev y (c • (1:S)) at hy
  change ev y (V a (θ R) j) = ev y (V (c • a) 1 j)
  simp only [V,map_smul,map_mul,hy,map_one,Pi.smul_apply,smul_eq_mul]
  ring

def Hook.Slab (R : ℝ) (f : S) : Prop := ∀ x : X, R < |x 0| → Near x f 0
def Hook.remainder (a : X) (R : ℝ) (j : I) := w (V a (θ R)) j - a j • θ R

theorem Hook.slabC {R : ℝ} (hr : 0 < R) (a : X) (i j k : I) :
    Slab R (C (V a (θ R)) i j k) := by
  intro x hx
  obtain ⟨c,hc⟩ := plateau hr hx
  simpa only [plateauC] using nearC (localV hc a) i j k

theorem Hook.slabRemainder {R : ℝ} (hr : 0 < R) (a : X) (j : I) :
    Slab R (remainder a R j) := by
  intro x hx
  obtain ⟨c,hc⟩ := plateau hr hx
  have h := (nearW (localV hc a) j).minus (hc.scaled (a j))
  rw [plateauW,Pi.smul_apply,smul_eq_mul,smul_smul,mul_comm c,sub_self] at h
  exact h

private theorem Hook.slabDW {R : ℝ} (hr : 0 < R) (a : X) (i j : I) :
    Slab R (U i (w (V a (θ R)) j)) := by
  intro x hx
  obtain ⟨c,hc⟩ := plateau hr hx
  have h := ((nearW (localV hc a) j).diff i).scaled (sg i)
  have h1 : D i 1 = 0 := by
    apply extS; intro y
    change fderiv ℝ (fun _ : X => (1:ℝ)) y (e i) = ev y 0
    simp
  rw [plateauW,map_smul,h1,smul_zero,smul_zero] at h
  exact h


abbrev Hook.Space := EuclideanSpace ℝ (Fin 3)

def Hook.spatial : X →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => x j.succ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def Hook.cutoff : ContDiffBump (0 : Space) := ⟨2,3,by norm_num,by norm_num⟩

def Hook.χ (R : ℝ) : S :=
  mk (fun x => cutoff (R⁻¹ • spatial x))
    (cutoff.contDiff.comp (contDiff_const.smul spatial.contDiff))

theorem Hook.cutoff_one {R : ℝ} (hr : 0 < R) {x : X} (hx : ‖spatial x‖ ≤ 2*R) :
    ev x (χ R) = 1 := by
  apply cutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hr]
  change ‖spatial x‖ ≤ R * 2
  rwa [mul_comm]

theorem Hook.cutoff_zero {R : ℝ} (hr : 0 < R) {x : X} (hx : 3*R ≤ ‖spatial x‖) :
    ev x (χ R) = 0 := by
  apply cutoff.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hr]
  change R * 3 ≤ ‖spatial x‖
  rwa [mul_comm]

private theorem Hook.nearInner {R : ℝ} (hr : 0 < R) {x : X} (hx : ‖spatial x‖ < 2*R) :
    Near x (χ R) 1 := by
  filter_upwards [spatial.continuous.norm.continuousAt (gt_mem_nhds hx)] with y hy
  exact cutoff_one hr (le_of_lt hy)

private theorem Hook.nearOuter {R : ℝ} (hr : 0 < R) {x : X} (hx : 3*R < ‖spatial x‖) :
    Near x (χ R) 0 := by
  filter_upwards [spatial.continuous.norm.continuousAt (lt_mem_nhds hx)] with y hy
  exact cutoff_zero hr (le_of_lt hy)

private theorem Hook.nearZeroMul {x : X} {f : S} (h : Near x f 0) (b : S) : Near x (f*b) 0 := by
  unfold Near at *
  filter_upwards [h] with y hy
  change f.val y * b.val y = 0
  rw [hy]; exact zero_mul _

private theorem Hook.compactCylinder {R : ℝ} (hr : 0 < R) {f : S}
    (ht : Slab R f) (hs : ∀ x : X, 3*R < ‖spatial x‖ → Near x f 0) :
    HasCompactSupport f.val := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) (3*R)) ?_
  intro x hx
  have t : |x 0| ≤ R := le_of_not_gt fun h => hx (ht x h).atPoint
  have s : ‖spatial x‖ ≤ 3*R := le_of_not_gt fun h => hx (hs x h).atPoint
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  cases i using Fin.cases with
  | zero => rw [Real.norm_eq_abs]; linarith
  | succ j => exact (PiLp.norm_apply_le (spatial x) j).trans s

private theorem Hook.slabMul {R : ℝ} {f : S} (h : Slab R f) (b : S) : Slab R (b*f) := by
  rw [mul_comm]
  exact fun x hx => nearZeroMul (h x hx) b

private theorem Hook.compactCut {R : ℝ} (hr : 0 < R) {f : S} (h : Slab R f) :
    HasCompactSupport (χ R * f).val :=
  compactCylinder hr (slabMul h _) fun _ hx => nearZeroMul (nearOuter hr hx) f

/-- The actual test in physical coordinates, including the minus sign of E.1. -/
def Hook.test (a : X) (R : ℝ) : Tensor := weighted (-(χ R)) (V a (θ R))

theorem Hook.test_regular {R : ℝ} (hr : 0 < R) (a : X) (i j k : I) :
    ContDiff ℝ ∞ (test a R i j k).val ∧ HasCompactSupport (test a R i j k).val := by
  refine ⟨cd _,?_⟩
  rw [test,weighted,neg_mul]
  exact (compactCut hr (slabC hr a i j k)).comp_left (g := fun t : ℝ => -t) neg_zero

/-- A compact spacetime cylinder containing the fixed word. -/
def Hook.InBox (ρ : ℝ) (y : X) := |y 0| ≤ ρ ∧ ‖spatial y‖ ≤ ρ

def Hook.Apart (ρ : ℝ) (f : S) :=
  ∀ x ∈ tsupport f.val, ∀ y, InBox ρ y → |x 0 - y 0| < ‖spatial x - spatial y‖

structure Hook.Edge (R : ℝ) (f : S) : Prop where
  time : Slab R f
  inner : ∀ x : X, ‖spatial x‖ < 2*R → Near x f 0
  outer : ∀ x : X, 3*R < ‖spatial x‖ → Near x f 0

private theorem Hook.D_one (i : I) : D i 1 = 0 := by
  apply extS; intro y
  change fderiv ℝ (fun _ : X => (1:ℝ)) y (e i) = ev y 0
  simp

private theorem Hook.edgeD {R : ℝ} (hr : 0 < R) {f : S} (h : Slab R f) (i : I) :
    Edge R (D i (χ R) * f) := by
  refine ⟨slabMul h _,fun x hx => ?_,fun x hx => ?_⟩
  · exact nearZeroMul (by simpa only [D_one] using (nearInner hr hx).diff i) _
  · exact nearZeroMul (by simpa only [map_zero] using (nearOuter hr hx).diff i) _

private theorem Hook.Edge.scaled {R : ℝ} {f : S} (h : Edge R f) (c : ℝ) : Edge R (c • f) := by
  have a {x} (u : Near x f 0) : Near x (c • f) 0 := by simpa using u.scaled c
  exact ⟨fun x hx => a (h.time x hx),fun x hx => a (h.inner x hx),fun x hx => a (h.outer x hx)⟩

private theorem Hook.edgeU {R : ℝ} (hr : 0 < R) {f : S} (h : Slab R f) (i : I) :
    Edge R (U i (χ R) * f) := by
  rw [Ueq,smul_mul_assoc]
  exact (edgeD hr h i).scaled _

private theorem Hook.Edge.diff {R : ℝ} {f : S} (h : Edge R f) (i : I) : Edge R (U i f) := by
  have a {x} (u : Near x f 0) : Near x (D i f) 0 := by simpa using u.diff i
  have hd : Edge R (D i f) :=
    ⟨fun x hx => a (h.time x hx),fun x hx => a (h.inner x hx),fun x hx => a (h.outer x hx)⟩
  exact hd.scaled _

theorem Hook.Edge.spacelike {R ρ : ℝ} {f : S} (h : Edge R f) (hR : 2*ρ < R) : Apart ρ f := by
  intro x hx y hy
  have hx' : ¬Near x f 0 := fun u => (not_mem_tsupport_iff_eventuallyEq.mpr u) hx
  have ht : |x 0| ≤ R := le_of_not_gt fun t => hx' (h.time x t)
  have hs : 2*R ≤ ‖spatial x‖ := le_of_not_gt fun t => hx' (h.inner x t)
  linarith [abs_sub (x 0) (y 0), norm_sub_norm_le (spatial x) (spatial y), hy.1,hy.2]


/-- The time derivative has integral one on the entire real line. -/
theorem Hook.gate_mass {R : ℝ} (hr : 0 < R) :
    ContDiff ℝ ∞ (deriv (gate R)) ∧
    Function.support (deriv (gate R)) ⊆ Set.Icc (-R) R ∧
    (∫ t, deriv (gate R) t) = 1 := by
  have hs : ContDiff ℝ ∞ (deriv (gate R)) := (contDiff_infty_iff_deriv.mp (smoothGate R)).2
  have off (t : ℝ) (ht : t ∉ Set.Icc (-R) R) : deriv (gate R) t = 0 := by
    by_cases h : t < -R
    · have a : gate R =ᶠ[𝓝 t] (fun _ => 0) :=
        (gt_mem_nhds h).mono fun _ hy => past hr hy.le
      rw [a.deriv_eq]; simp
    · have t' : R < t := lt_of_not_ge fun k => ht ⟨le_of_not_gt h,k⟩
      have a : gate R =ᶠ[𝓝 t] (fun _ => 1) :=
        (lt_mem_nhds t').mono fun _ hy => future hr hy.le
      rw [a.deriv_eq]; simp
  refine ⟨hs,fun t ht => Classical.byContradiction fun h => ht (off t h),?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show -R ≤ R by linarith),
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ => (smoothGate R).differentiable (by simp) t)
        (hs.continuous.intervalIntegrable _ _),future hr le_rfl,past hr le_rfl,sub_zero]

def Hook.pulse (R : ℝ) : S :=
  mk (fun x => deriv (gate R) (x 0))
    ((contDiff_infty_iff_deriv.mp (smoothGate R)).2.comp (contDiff_apply ℝ ℝ 0))

private theorem Hook.Uθ (R : ℝ) (i : I) : U i (θ R) = if i = 0 then pulse R else 0 := by
  rw [Ueq]
  apply extS; intro x
  have hd := (((smoothGate R).differentiable (by simp) (x 0)).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (0:I) x)).fderiv
  rw [map_smul]
  change sg i • fderiv ℝ (gate R ∘ fun y : X => y 0) x (e i) = _
  rw [hd]
  by_cases h : i = 0
  · subst i
    simp [sg,e]; rfl
  · simp [h,e,Pi.single_apply,Ne.symm h]

def Hook.pull (R : ℝ) : S →ₐ[ℝ] S where
  toFun f := mk (fun x => f.val (R⁻¹ • x)) ((cd f).comp (contDiff_const.smul contDiff_id))
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem Hook.D_pull (R : ℝ) (i : I) (f : S) :
    D i (pull R f) = R⁻¹ • pull R (D i f) := by
  apply extS; intro x
  let L := R⁻¹ • ContinuousLinearMap.id ℝ X
  change fderiv ℝ (f.val ∘ L) x (e i) = R⁻¹ • fderiv ℝ f.val (L x) (e i)
  rw [((dif f (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  simp [L]

private theorem Hook.U_pull (R : ℝ) (i : I) (f : S) :
    U i (pull R f) = R⁻¹ • pull R (U i f) := by
  simp only [Ueq,D_pull,map_smul]
  rw [smul_comm]

private theorem Hook.pull_V {R : ℝ} (hr : 0 < R) (a : X) (j : I) :
    V a (θ R) j = R • R • pull R (V a (θ 1) j) := by
  have t : pull R (θ 1) = θ R := by
    apply extS; intro x
    change gate 1 (R⁻¹ * x 0) = gate R (x 0)
    simp [gate]
  have q : pull R quad = R⁻¹ • R⁻¹ • quad := by
    unfold quad
    rw [map_sum,Finset.smul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply extS; intro x
    simp only [map_smul,map_mul,smul_eq_mul]
    change sg i * (R⁻¹ * x i * (R⁻¹ * x i)) = R⁻¹ * (R⁻¹ * (sg i * (x i * x i)))
    ring
  apply extS; intro x
  simp only [V,map_smul,map_mul,t,q,smul_eq_mul]
  field_simp
  ring

private theorem Hook.B_scale {R : ℝ} (hr : 0 < R) (a : X) (i j : I) :
    B (V a (θ R)) i j = R • pull R (B (V a (θ 1)) i j) := by
  simp only [B,pull_V hr,map_smul,U_pull,smul_inv_smul₀ hr.ne',map_sub,smul_sub]

private theorem Hook.w_scale {R : ℝ} (hr : 0 < R) (a : X) (j : I) :
    w (V a (θ R)) j = pull R (w (V a (θ 1)) j) := by
  simp only [w,B_scale hr,map_smul,D_pull,smul_inv_smul₀ hr.ne',map_sum]

theorem Hook.test_scale {R : ℝ} (hr : 0 < R) (a : X) (i j k : I) :
    test a R i j k = pull R (test a 1 i j k) := by
  have cut : pull R (χ 1) = χ R := by
    apply extS; intro x
    change cutoff ((1:ℝ)⁻¹ • spatial (R⁻¹ • x)) = cutoff (R⁻¹ • spatial x)
    simp
  simp only [test,weighted,C,w_scale hr,B_scale hr,map_smul,U_pull,smul_inv_smul₀ hr.ne',
    map_sub,map_add,map_neg,map_mul,cut]


/-- Orientation epsilon_{0123} = 1. -/
def Hook.eps (i j r s : I) : ℝ :=
  Matrix.detRowAlternating ![e i,e j,e r,e s]

theorem Hook.orientation : eps 0 1 2 3 = 1 := by
  have h : ![e 0,e 1,e 2,e 3] = (1 : Matrix I I ℝ) := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  unfold eps
  rw [h]
  exact Matrix.det_one

private theorem Hook.eps13 (i j r s : I) : eps i j r s = -eps r j i s := by
  have h : ![e i,e j,e r,e s] = ![e r,e j,e i,e s] ∘ Equiv.swap (0:I) 2 := by
    funext k; fin_cases k <;> rfl
  unfold eps
  rw [h]
  exact (Matrix.detRowAlternating (n := I) (R := ℝ)).map_swap _ (show (0:I) ≠ 2 by decide)

private theorem Hook.eps23 (i j r s : I) : eps i j r s = -eps i r j s := by
  have h : ![e i,e j,e r,e s] = ![e i,e r,e j,e s] ∘ Equiv.swap (1:I) 2 := by
    funext k; fin_cases k <;> rfl
  unfold eps
  rw [h]
  exact (Matrix.detRowAlternating (n := I) (R := ℝ)).map_swap _ (show (1:I) ≠ 2 by decide)

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

def Hook.Compact (f : Tensor) := ∀ i j k, HasCompactSupport (f i j k).val

/-- Real-linear reads on smooth functions. Only the values on compact
tests enter the physical hypotheses. The extension away from compact
support is immaterial. -/
abbrev Hook.Read (Y : Type*) [AddCommGroup Y] [Module ℝ Y] := S →ₗ[ℝ] Y

def Hook.Local (ρ : ℝ) (A : Read Y) :=
  ∀ f : S, HasCompactSupport f.val → Apart ρ f → A f = 0

private theorem Hook.edge_zero {ρ R : ℝ} {A : Read Y} (ha : Local ρ A)
    (hr : 0 < R) (hR : 2*ρ < R) {f : S} (h : Edge R f) : A f = 0 :=
  ha f (compactCylinder hr h.time h.outer) (h.spacelike hR)

/-- F_{ij} = ε_{ijrs} ∂^r J^s, with the distributional minus sign. -/
def Hook.dual (J : I → Read Y) (i j : I) : Read Y :=
  -(∑ r, ∑ s, eps i j r s • (J s).comp (U r))

private theorem Hook.dual_apply (J : I → Read Y) (i j : I) (f : S) :
    dual J i j f = -∑ r, ∑ s, eps i j r s • J s (U r f) := by
  simp only [dual,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.comp_apply]

private theorem Hook.dual_edge {J : I → Read Y} {ρ R : ℝ} (hj : ∀ s, Local ρ (J s))
    (hr : 0 < R) (hR : 2*ρ < R) {f : S} (h : Edge R f) (i j : I) : dual J i j f = 0 := by
  rw [dual_apply]
  simp only [edge_zero (hj _) hr hR (h.diff _),smul_zero,Finset.sum_const_zero,neg_zero]

private theorem Hook.hessian13 (J : I → Read Y) (b : I → S) (u : S) :
    ∑ i, ∑ j, ∑ r, ∑ s, eps i j r s • J s (u * U r (U i (b j))) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  apply swap_zero
  intro i r
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eps13 i j r s,neg_smul,UU r i]

private theorem Hook.hessian23 (J : I → Read Y) (b : I → S) (u : S) :
    ∑ i, ∑ j, ∑ r, ∑ s, eps i j r s • J s (u * U r (U j (b i))) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  apply swap_zero
  intro j r
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eps23 i j r s,neg_smul,UU r j]

/-- Exact axial integration by parts. The two Hessian sums cancel
separately, before any locality assumption. -/
theorem Hook.axial_boundary (J : I → Read Y) (b : I → S) (u : S) :
    ∑ i, ∑ j, dual J i j (u * B b i j) =
      -∑ i, ∑ j, ∑ r, ∑ s, eps i j r s • J s (U r u * B b i j) := by
  have prod (i j r : I) : U r (u * B b i j) =
      U r u * B b i j + (u * U r (U i (b j)) - u * U r (U j (b i))) := by
    rw [U_mul]; simp only [B,map_sub,mul_sub]
  simp only [dual_apply,prod,map_add,map_sub,smul_add,smul_sub,
    Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    hessian13,hessian23,sub_zero,add_zero]

theorem Hook.axial_local {J : I → Read Y} {ρ R : ℝ} (hj : ∀ s, Local ρ (J s))
    (hr : 0 < R) (hR : 2*ρ < R) (a : X) :
    ∑ i, ∑ j, dual J i j (χ R * B (w (V a (θ R))) i j) = 0 := by
  rw [axial_boundary,neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  have slab : Slab R (B (w (V a (θ R))) i j) := by
    intro x hx
    simpa only [sub_zero] using
      (slabDW hr a i j x hx).minus (slabDW hr a j i x hx)
  rw [edge_zero (hj s) hr hR (edgeU hr slab r),smul_zero]


/-- Compactly tested stress conservation in the second slot. -/
def Hook.Conserved (T : I → I → Read Y) :=
  ∀ j (f : S), HasCompactSupport f.val → (∑ k, T j k (U k f)) = 0

/-- Ordinary stress-tensor translation input for any normalized smooth
time smear supported in the specified interval and a spatial cutoff.
P j is the local action of the translation generator. -/
def Hook.StressAction (T : I → I → Read Y) (P : I → Y) (ρ : ℝ) :=
  ∀ R : ℝ, 0 < R → 2*ρ < R → ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
    Function.support h ⊆ Set.Icc (-R) R → (∫ t, h t) = 1 →
    ∀ f : S, (∀ x, ev x f = h (x 0)) → ∀ j, T j 0 (χ R * f) = P j

private theorem Hook.shift_zero {T : I → I → Read Y} {ρ R : ℝ}
    (loc : ∀ j k, Local ρ (T j k)) (cons : Conserved T) (hr : 0 < R) (hR : 2*ρ < R)
    (j : I) {f : S} (hf : Slab R f) :
    ∑ k, T j k (χ R * U k f) = 0 := by
  refine Eq.trans ?_ (cons j _ (compactCut hr hf))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [U_mul,map_add,edge_zero (loc j k) hr hR (edgeU hr hf k),zero_add]

theorem Hook.stress_local {T : I → I → Read Y} {P : I → Y} {ρ R : ℝ}
    (loc : ∀ j k, Local ρ (T j k)) (cons : Conserved T)
    (stress : StressAction T P ρ) (hr : 0 < R) (hR : 2*ρ < R) (a : X) (j : I) :
    ∑ k, T j k (χ R * U k (w (V a (θ R)) j)) = a j • P j := by
  have h := shift_zero loc cons hr hR j (slabRemainder hr a j)
  simp only [remainder,map_sub,mul_sub,Finset.sum_sub_distrib] at h
  rw [sub_eq_zero.mp h,Finset.sum_eq_single (0:I)]
  · obtain ⟨hc,hs,hm⟩ := gate_mass hr
    rw [map_smul,Uθ,if_pos rfl,mul_smul_comm,map_smul,
        stress R hr hR _ hc hs hm (pulse R) (fun _ => rfl)]
  · intro k _ hk
    simp [Uθ,hk]
  · simp

/-- Xu (7.1) as a distribution on tensor tests, using the transpose
projection and the two distributional derivatives. -/
def Hook.field (T : I → I → Read Y) (J : I → Read Y) (c : ℝ) (f : Tensor) : Y :=
  -(∑ j, ∑ k, T j k (∑ i, D i (project f i j k))) -
    c • (∑ i, ∑ j, dual J i j (∑ k, D k (project f i j k)))

private theorem Hook.byParts (R : ℝ) (f : I → S) :
    ∑ i, D i (-(χ R) * f i) =
      -((∑ i, D i (χ R) * f i) + χ R * ∑ i, D i (f i)) := by
  simp only [neg_mul,map_neg,D_mul,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.mul_sum]

private theorem Hook.stress_pair {T : I → I → Read Y} {ρ R : ℝ}
    (loc : ∀ j k, Local ρ (T j k)) (hr : 0 < R) (hR : 2*ρ < R)
    (a : X) (j k : I) :
    T j k (∑ i, D i (test a R i j k)) =
      -T j k (χ R * U k (w (V a (θ R)) j)) := by
  unfold test weighted
  rw [byParts R (fun i => C (V a (θ R)) i j k),divFirst,map_neg,map_add,map_sum]
  have h (i : I) := edge_zero (loc j k) hr hR (edgeD hr (slabC hr a i j k) i)
  simp only [h,Finset.sum_const_zero,zero_add]

private theorem Hook.axial_pair {J : I → Read Y} {ρ R : ℝ}
    (loc : ∀ s, Local ρ (J s)) (hr : 0 < R) (hR : 2*ρ < R)
    (a : X) (i j : I) :
    dual J i j (∑ k, D k (test a R i j k)) =
      -dual J i j (χ R * B (w (V a (θ R))) i j) := by
  unfold test weighted
  rw [byParts R (C (V a (θ R)) i j),divLast,map_neg,map_add,map_sum]
  have h (k : I) := dual_edge loc hr hR (edgeD hr (slabC hr a i j k) k) i j
  simp only [h,Finset.sum_const_zero,zero_add,B]

/-- Weak local translation identity for every real improvement coefficient.
No input names the projected tensor or a Ward identity for its smears. -/
theorem Hook.local_action {T : I → I → Read Y} {J : I → Read Y} {P : I → Y} {ρ R : ℝ}
    (ltT : ∀ j k, Local ρ (T j k)) (ltJ : ∀ s, Local ρ (J s))
    (cons : Conserved T) (stress : StressAction T P ρ)
    (hr : 0 < R) (hR : 2*ρ < R) (a : X) (c : ℝ) :
    field T J c (test a R) = ∑ j, a j • P j := by
  have proj : project (test a R) = test a R := projected _ _
  rw [field,proj]
  simp only [stress_pair ltT hr hR,axial_pair ltJ hr hR,Finset.sum_neg_distrib,
    axial_local ltJ hr hR,neg_zero,smul_zero,sub_zero,neg_neg,
    stress_local ltT cons stress hr hR]

theorem Hook.local_basis {T : I → I → Read Y} {J : I → Read Y} {P : I → Y} {ρ R : ℝ}
    (ltT : ∀ j k, Local ρ (T j k)) (ltJ : ∀ s, Local ρ (J s))
    (cons : Conserved T) (stress : StressAction T P ρ)
    (hr : 0 < R) (hR : 2*ρ < R) (μ : I) (c : ℝ) :
    field T J c (test (e μ) R) = P μ := by
  rw [local_action ltT ltJ cons stress hr hR]
  simp [e,Pi.single_apply,ite_smul]


/-- Pairing with any real-linear read commutes with the construction,
in particular a commutator on a common domain or its matrix element. -/
theorem Hook.field_map {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (W : Y →ₗ[ℝ] Z) (T : I → I → Read Y) (J : I → Read Y) (c : ℝ) (f : Tensor) :
    W (field T J c f) =
      field (fun j k => W.comp (T j k)) (fun s => W.comp (J s)) c f := by
  simp only [field,dual_apply,LinearMap.comp_apply,map_sub,map_neg,map_smul,map_sum]


/-- Genuine smooth compact tests form a real vector subspace. -/
def Hook.compactTests : Submodule ℝ S where
  carrier := {f | HasCompactSupport f.val}
  zero_mem' := (HasCompactSupport.zero : HasCompactSupport (0 : X → ℝ))
  add_mem' := by
    intro f g hf hg
    exact (show HasCompactSupport f.val from hf).add (show HasCompactSupport g.val from hg)
  smul_mem' := by
    intro c f hf
    exact (show HasCompactSupport f.val from hf).comp_left
      (g := fun t : ℝ => c • t) (smul_zero c)

/-- The extension convention for distributional reads is always available. -/
theorem Hook.extend (F : compactTests →ₗ[ℝ] Y) :
    ∃ G : Read Y, G.comp compactTests.subtype = F :=
  F.exists_extend

private theorem Hook.diff_compact (i : I) {f : S} (hf : f ∈ compactTests) :
    D i f ∈ compactTests :=
  ((show HasCompactSupport f.val from hf).fderiv ℝ).comp_left
    (g := fun l : X →L[ℝ] ℝ => l (e i)) rfl

private theorem Hook.project_compact {f : Tensor} (hf : Compact f) (i j k : I) :
    project f i j k ∈ compactTests := by
  have ha (u v z : I) : alt f u v z ∈ compactTests :=
    compactTests.smul_mem _ (compactTests.sub_mem (hf u v z) (hf v u z))
  have ht (v : I) : tr (alt f) v ∈ compactTests :=
    compactTests.sum_mem fun u _ => compactTests.smul_mem _ (ha u v u)
  exact compactTests.sub_mem
    (compactTests.sub_mem (ha i j k) (compactTests.smul_mem _ (compactTests.add_mem
      (compactTests.add_mem (ha i j k) (ha j k i)) (ha k i j))))
    (compactTests.smul_mem _ (compactTests.sub_mem (compactTests.smul_mem _ (ht j))
      (compactTests.smul_mem _ (ht i))))

/-- Projected smears have no dependence on values of the extension
outside the space of compact tests, including the second current derivative. -/
theorem Hook.field_congr {T T' : I → I → Read Y} {J J' : I → Read Y}
    (ht : ∀ j k, (T j k).comp compactTests.subtype = (T' j k).comp compactTests.subtype)
    (hj : ∀ s, (J s).comp compactTests.subtype = (J' s).comp compactTests.subtype)
    (c : ℝ) {f : Tensor} (hf : Compact f) : field T J c f = field T' J' c f := by
  have a (j k : I) : T j k (∑ i, D i (project f i j k)) =
      T' j k (∑ i, D i (project f i j k)) :=
    DFunLike.congr_fun (ht j k) ⟨∑ i, D i (project f i j k),compactTests.sum_mem fun i _ =>
      diff_compact i (project_compact hf i j k)⟩
  have b (i j : I) : dual J i j (∑ k, D k (project f i j k)) =
      dual J' i j (∑ k, D k (project f i j k)) := by
    rw [dual_apply,dual_apply]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    apply congrArg (fun z : Y => eps i j r s • z)
    exact DFunLike.congr_fun (hj s) ⟨U r (∑ k, D k (project f i j k)),compactTests.smul_mem (sg r)
      (diff_compact r (compactTests.sum_mem fun k _ =>
        diff_compact k (project_compact hf i j k)))⟩
  simp only [field,a,b]

section Domain
variable {E : Type*} [Ring E] [Algebra ℝ E]

def Hook.bracket (A : E) : E →ₗ[ℝ] E where
  toFun L := L * A - A * L
  map_add' := by intros; rw [add_mul,mul_add]; abel
  map_smul' := by intros; rw [smul_mul_assoc,mul_smul_comm,smul_sub]; rfl


/-- Locality and the standard unprojected stress action for one word A.
E may be the algebra of operators preserving a common invariant domain. -/
structure Hook.Word (T : I → I → Read E) (J : I → Read E) (P : I → E)
    (A : E) (ρ : ℝ) : Prop where
  stressLocal : ∀ j k, Local ρ ((bracket A).comp (T j k))
  axialLocal : ∀ s, Local ρ ((bracket A).comp (J s))
  translate : StressAction (fun j k => (bracket A).comp (T j k)) (fun j => bracket A (P j)) ρ

theorem Hook.ward {T : I → I → Read E} {J : I → Read E} {P : I → E}
    {A : E} {ρ R : ℝ} (cons : Conserved T) (word : Word T J P A ρ)
    (hr : 0 < R) (hR : 2*ρ < R) (μ : I) (c : ℝ) :
    field T J c (test (e μ) R) * A - A * field T J c (test (e μ) R) =
      P μ * A - A * P μ := by
  have hcons : Conserved (fun j k => (bracket A).comp (T j k)) := by
    intro j f hf
    simp only [LinearMap.comp_apply,← map_sum,cons j f hf,map_zero]
  change bracket A (field T J c (test (e μ) R)) = bracket A (P μ)
  rw [field_map]
  exact local_basis word.stressLocal word.axialLocal hcons word.translate hr hR μ c

def Hook.translate [SMul ℂ E] (P : I → E) (μ : I) (A : E) : E :=
  Complex.I • (P μ * A - A * P μ)

theorem Hook.ward_i [SMul ℂ E] {T : I → I → Read E} {J : I → Read E} {P : I → E}
    {A : E} {ρ R : ℝ} (cons : Conserved T) (word : Word T J P A ρ)
    (hr : 0 < R) (hR : 2*ρ < R) (μ : I) (c : ℝ) :
    let L := field T J c (test (e μ) R)
    Complex.I • (L * A - A * L) = translate P μ A := by
  dsimp only [translate]
  rw [ward cons word hr hR]

end Domain

/-! Strengthening: a single ordinary stress measurement on each word
suffices. Move the time average by a compact primitive, then change
the spatial cutoff by locality. -/

private theorem Hook.primitive {R : ℝ} (hr : 0 < R) {h : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ h) (hs : Function.support h ⊆ Set.Icc (-R) R)
    (hm : (∫ t, h t) = 0) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, HasDerivAt b (h t) t) ∧
      ∀ t, R < |t| → b t = 0 := by
  let b := fun t => ∫ y in (-R-1)..t, h y
  have hb (t : ℝ) : HasDerivAt b (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.continuous.intervalIntegrable _ _)
      hc.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuous.continuousAt
  refine ⟨b,contDiff_infty_iff_deriv.mpr ⟨fun t => (hb t).differentiableAt,?_⟩,hb,?_⟩
  · rwa [show deriv b = h from funext fun t => (hb t).deriv]
  · intro t ht
    rcases lt_abs.mp ht with ha | ha
    · unfold b
      rw [intervalIntegral.integral_of_le (show -R-1 ≤ t by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero,hm]
      intro y hy
      by_contra hne
      have he := hs (show y ∈ Function.support h from hne)
      exact hy ⟨by linarith [he.1],by linarith [he.2]⟩
    · have he : Set.EqOn h (fun _ => 0) (Set.uIcc (-R-1) t) := by
        intro y hy
        by_contra hne
        have hs' := hs (show y ∈ Function.support h from hne)
        have ht' : y ≤ max (-R-1) t := hy.2
        rcases le_max_iff.mp ht' with k|k <;> linarith [hs'.1]
      unfold b
      rw [intervalIntegral.integral_congr he]
      simp

private theorem Hook.time_change {T : I → I → Read Y} {ρ R : ℝ}
    (loc : ∀ j k, Local ρ (T j k)) (cons : Conserved T) (hr : 0 < R) (hR : 2*ρ < R)
    {h : ℝ → ℝ} (hc : ContDiff ℝ ∞ h) (hs : Function.support h ⊆ Set.Icc (-R) R)
    (hm : (∫ t, h t) = 0) (f : S) (hf : ∀ x, ev x f = h (x 0)) (j : I) :
    T j 0 (χ R * f) = 0 := by
  obtain ⟨b,hb,hd,ho⟩ := primitive hr hc hs hm
  let u := mk (fun x : X => b (x 0)) (hb.comp (contDiff_apply ℝ ℝ 0))
  have ht : Slab R u := by
    intro x hx
    filter_upwards [(continuous_apply (0:I) : Continuous (fun x : X => x 0)).abs.continuousAt
      (lt_mem_nhds hx)] with y hy
    exact ho _ hy
  have hu (i : I) : U i u = if i = 0 then f else 0 := by
    rw [Ueq]
    apply extS; intro x
    have d := ((hd (x 0)).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (0:I) x)).fderiv
    rw [map_smul]
    change sg i • fderiv ℝ (b ∘ fun y : X => y 0) x (e i) = _
    rw [d]
    by_cases hi : i = 0
    · subst i
      simp [sg,e,hf]
    · simp [hi,e,Pi.single_apply,Ne.symm hi]
  have a := shift_zero loc cons hr hR j ht
  rw [Finset.sum_eq_single (0:I)] at a
  · simpa only [hu,if_pos rfl] using a
  · intro k _ hk
    simp [hu,hk]
  · simp

/-- Input at one finite radius with one ordinary compact time profile.
No reference to the hook construction occurs in this statement. -/
def Hook.Measured (T : I → I → Read Y) (P : I → Y) (r : ℝ) :=
  ∃ (h : ℝ → ℝ) (f : S), ContDiff ℝ ∞ h ∧ Function.support h ⊆ Set.Icc (-r) r ∧
    (∫ t, h t) = 1 ∧ (∀ x, ev x f = h (x 0)) ∧ ∀ j, T j 0 (χ r * f) = P j

private theorem Hook.spatial_change {ρ R r : ℝ} (hr : 0 < r) (hρ : 2*ρ < r) (hR : r ≤ R)
    {F : Read Y} (loc : Local ρ F) {f : S} (ht : Slab r f) :
    F (χ R * f) = F (χ r * f) := by
  have hR' := hr.trans_le hR
  have hs : Slab R f := fun y hy => ht y (hR.trans_lt hy)
  rw [← sub_eq_zero,← map_sub]
  apply loc
  · refine compactCylinder hR' ?_ ?_
    · intro x k
      simpa only [sub_zero] using (slabMul hs (χ R) x k).minus (slabMul hs (χ r) x k)
    · intro x k
      simpa only [sub_zero] using (nearZeroMul (nearOuter hR' k) f).minus
        (nearZeroMul (nearOuter hr (x := x) (by linarith)) f)
  · intro x hx y hy
    have a : ¬Near x (χ R * f - χ r * f) 0 :=
      fun u => (not_mem_tsupport_iff_eventuallyEq.mpr u) hx
    have t : |x 0| ≤ r := by
      refine le_of_not_gt fun k => a ?_
      simpa using (slabMul ht (χ R) x k).minus (slabMul ht (χ r) x k)
    have s : 2*r ≤ ‖spatial x‖ := by
      refine le_of_not_gt fun k => a ?_
      have eq := (nearInner hR' (x := x) (by linarith)).minus (nearInner hr k)
      rw [sub_self] at eq
      rw [← sub_mul]
      exact nearZeroMul eq f
    linarith [abs_sub (x 0) (y 0),norm_sub_norm_le (spatial x) (spatial y),hy.1,hy.2]

theorem Hook.stress_from_one {T : I → I → Read Y} {P : I → Y} {ρ r : ℝ}
    (hr : 0 < r) (hρ : 2*ρ < r) (loc : ∀ j k, Local ρ (T j k))
    (cons : Conserved T) (one : Measured T P r) :
    StressAction T P r := by
  obtain ⟨g,b,hg,gs,gm,hb,meas⟩ := one
  intro R hR hR' h hc hs hm f hf j
  have rR : r ≤ R := by linarith
  have ht : Slab r b := by
    intro x hx
    filter_upwards [(continuous_apply (0:I) : Continuous (fun x : X => x 0)).abs.continuousAt
      (lt_mem_nhds hx)] with y hy
    change ev y b = 0
    rw [hb]
    by_contra hn
    exact (not_le.mpr hy) (abs_le.mpr (gs (show y 0 ∈ Function.support g from hn)))
  have diff : Function.support (fun t => h t - g t) ⊆ Set.Icc (-R) R := by
    intro t ht'
    by_contra k
    have h1 : h t = 0 := Classical.byContradiction fun hn => k (hs hn)
    have h2 : g t = 0 := by
      by_contra hn
      have hh := gs (show t ∈ Function.support g from hn)
      exact k ⟨by linarith [hh.1],by linarith [hh.2]⟩
    exact ht' (show h t - g t = 0 by rw [h1,h2,sub_zero])
  have mass : (∫ t, h t - g t) = 0 := by
    rw [integral_sub (hc.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs))
      (hg.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc gs)),hm,gm,sub_self]
  have z := time_change loc cons hR (by linarith) (hc.sub hg) diff mass (f - b)
    (fun x => by rw [map_sub,hf,hb]) j
  rw [mul_sub,map_sub,spatial_change hr hρ rR (loc j 0) ht,meas] at z
  exact sub_eq_zero.mp z

private theorem Hook.enlarge {F : Read Y} {r ρ : ℝ} (h : ρ ≤ r) (loc : Local ρ F) : Local r F := by
  intro f hc ha
  exact loc f hc fun x hx y hy => ha x hx y ⟨hy.1.trans h,hy.2.trans h⟩

/-- Construct the word data used by the E2 and vacuum interfaces
from a single ordinary stress measurement (one per local word). -/
theorem Hook.word_from_one {E : Type*} [Ring E] [Algebra ℝ E]
    {T : I → I → Read E} {J : I → Read E} {P : I → E} {A : E} {ρ r : ℝ}
    (hr : 0 < r) (hρ : 2*ρ < r) (cons : Conserved T)
    (ltT : ∀ j k, Local ρ ((bracket A).comp (T j k)))
    (ltJ : ∀ s, Local ρ ((bracket A).comp (J s)))
    (one : Measured (fun j k => (bracket A).comp (T j k)) (fun j => bracket A (P j)) r) :
    Word T J P A r := by
  have he : ρ ≤ r := by linarith
  refine ⟨fun j k => enlarge he (ltT j k), fun j => enlarge he (ltJ j),
    stress_from_one hr hρ ltT ?_ one⟩
  intro j f hf
  simp only [LinearMap.comp_apply,← map_sum,cons j f hf,map_zero]

section ComplexDomain
attribute [local instance 1100] Algebra.toModule

/-- E.1 with the primitive physical inputs exposed: conservation,
spacelike commutation and one *ordinary* stress measurement per word.
All four translations use fixed compactly supported unit profiles. -/
theorem Hook.E1 {E : Type*} [Ring E] [Algebra ℝ E] [Algebra ℂ E] [IsScalarTower ℝ ℂ E]
    {T : I → I → Read E} {J : I → Read E} {P : I → E} {A : E} {ρ r : ℝ}
    (hr : 0 < r) (hρ : 2*ρ < r) (cons : Conserved T)
    (ltT : ∀ j k, Local ρ ((bracket A).comp (T j k)))
    (ltJ : ∀ s, Local ρ ((bracket A).comp (J s)))
    (one : Measured (fun j k => (bracket A).comp (T j k)) (fun j => bracket A (P j)) r)
    (μ : I) (c : ℝ) :
    (∀ i j k, ContDiff ℝ ∞ (test (e μ) 1 i j k).val ∧
      HasCompactSupport (test (e μ) 1 i j k).val) ∧
    project (test (e μ) 1) = test (e μ) 1 ∧
    ∀ R : ℝ, 2*r < R →
      let L := field T J c (fun i j k => pull R (test (e μ) 1 i j k))
      Complex.I • (L * A - A * L) = translate P μ A := by
  refine ⟨test_regular one_pos _,projected _ _,?_⟩
  intro R hR
  have hp : 0 < R := by linarith
  have h : (fun i j k => pull R (test (e μ) 1 i j k)) = test (e μ) R :=
    funext fun i => funext fun j => funext fun k => (test_scale hp _ i j k).symm
  rw [h]
  exact ward_i cons (word_from_one hr hρ cons ltT ltJ one) hp hR μ c

end ComplexDomain


private theorem Hook.product_comm {E : Type*} [Ring E] {L P : E} (as : List E)
    (h : ∀ A ∈ as, L*A - A*L = P*A - A*P) :
    L*as.prod - as.prod*L = P*as.prod - as.prod*P := by
  have commute (A : E) (ha : A ∈ as) : Commute (L-P) A := by
    change (L-P)*A = A*(L-P)
    rw [sub_mul,mul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp (h A ha)
  have all : Commute (L-P) as.prod := Commute.list_prod_right as _ commute
  change (L-P)*as.prod = as.prod*(L-P) at all
  rw [sub_mul,mul_sub] at all
  exact sub_eq_sub_iff_sub_eq_sub.mp all

/-- The ordinary local action can be supplied on each factor alone.
The length threshold is common to the finitely many compact supports. -/
theorem Hook.product_ward {E : Type*} [Ring E] [Algebra ℝ E]
    {T : I → I → Read E} {J : I → Read E} {P : I → E}
    (cons : Conserved T) (as : List E)
    (words : ∀ A ∈ as, ∃ ρ, Word T J P A ρ) (μ : I) (c : ℝ) :
    ∀ᶠ R : ℝ in atTop,
      let L := field T J c (test (e μ) R)
      L*as.prod - as.prod*L = P μ*as.prod - as.prod*P μ := by
  classical
  have h : ∀ᶠ R : ℝ in atTop, ∀ A ∈ as.toFinset,
      field T J c (test (e μ) R)*A - A*field T J c (test (e μ) R) = P μ*A - A*P μ := by
    apply (Finset.eventually_all _).mpr
    intro A ha
    obtain ⟨ρ,hw⟩ := words A (List.mem_toFinset.mp ha)
    filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (2*ρ)] with R hr hR
    exact ward cons hw hr hR μ c
  filter_upwards [h] with R hr
  exact product_comm as fun A ha => hr A (List.mem_toFinset.mpr ha)

/-! The fixed unit profiles feed XuGap.ChargeBlock directly. -/

def Hook.times : ℕ → S → S
  | 0, f => f
  | k+1, f => D 0 (times k f)

private theorem Hook.times_support {f : S} (hf : HasCompactSupport f.val) (k : ℕ) :
    HasCompactSupport (times k f).val := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact (ih.fderiv ℝ).comp_left (g := fun l : X →L[ℝ] ℝ => l (e 0)) rfl

def Hook.profiles (f : S) (hf : HasCompactSupport f.val) : Profiles X (e 0) where
  f k x := ((times k f).val x : ℂ)
  cont k := Complex.continuous_ofReal.comp (cd _).continuous
  supp k := (times_support hf k).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  diff k x := by
    have h := (dif (times k f) x).hasFDerivAt.hasLineDerivAt (e 0)
    exact HasDerivAt.ofReal_comp h

abbrev Hook.Index := I × I × I
abbrev Hook.N := Fintype.card Index
def Hook.index (i : Fin N) : Index := (Fintype.equivFin Index).symm i
def Hook.component (f : Tensor) (i : Fin N) := f (index i).1 (index i).2.1 (index i).2.2

def Hook.profile (μ : I) (i : Fin N) : Profiles X (e 0) :=
  profiles (component (test (e μ) 1) i) (test_regular one_pos (e μ) _ _ _).2

theorem Hook.physical_profile {R : ℝ} (hr : 0 < R) (μ : I) (i : Fin N) (x : X) :
    ((component (test (e μ) R) i).val x : ℂ) = (profile μ i).f 0 (R⁻¹ • x) := by
  unfold component
  rw [test_scale hr]
  rfl

/-- A common bound for every translation direction and both adjoint orders. -/
def Hook.cost (k : ℕ) : ℝ := ∑ μ, ∑ i, ∫ x, ‖(profile μ i).f k x‖

theorem Hook.cost_nonneg (k : ℕ) : 0 ≤ cost k := by
  unfold cost
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => norm_nonneg _

private theorem Hook.cost_le (μ : I) (k : ℕ) :
    (∑ i, ∫ x, ‖(profile μ i).f k x‖) ≤ cost k :=
  Finset.single_le_sum (f := fun j => ∑ i, ∫ x, ‖(profile j i).f k x‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    (Finset.mem_univ μ)

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev Hook.Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

def Hook.block (μ : I) (R : ℝ) (d : Fin N → X → Op H) :=
  ∑ i, smear volume R ((profile μ i).f 0) (d i)

omit [CompleteSpace H] in
theorem Hook.chargeBlock {R M h : ℝ} (μ : I) {d : Fin N → X → Op H}
    (hb : ∀ i x, ‖d i x‖ ≤ M) (ht : 0 < h → ∀ i, TranslatedBlock (e 0) R M h (d i)) :
    ChargeBlock cost R M h (block μ R d) :=
  ⟨N,e 0,profile μ,d,rfl,cost_le μ,hb,ht⟩

theorem Hook.E2 {R M : ℝ} (μ : I) {d dstar : Fin N → X → Op H} {A Astar : Op H}
    (hd : ∀ i x, ‖d i x‖ ≤ M) (hs : ∀ i x, ‖dstar i x‖ ≤ M)
    (ha : ‖A‖ ≤ M) (ht : ‖Astar‖ ≤ M) :
    ‖commutator (block μ R d) (block μ R dstar) A Astar‖ ≤
      (2 * cost 0) * R^4 * (M*M) :=
  low_intermediate (chargeBlock μ hd (fun h => (lt_irrefl _ h).elim))
    (chargeBlock μ hs (fun h => (lt_irrefl _ h).elim)) ha ht


/-- The physical integral over undilated coordinates. -/
def Hook.physical (f : Tensor) (d : Fin N → X → Op H) :=
  ∑ i, ∫ x, ((component f i).val x : ℂ) • d i x

omit [CompleteSpace H] in
theorem Hook.physical_eq_block {R : ℝ} (hr : 0 < R) (μ : I) (d : Fin N → X → Op H) :
    physical (test (e μ) R) d = block μ R (fun i y => d i (R • y)) := by
  have dim : Module.finrank ℝ X = 4 := by
    simp [X,I,Module.finrank_pi_fintype]
  unfold physical block
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := fun y : X => (profile μ i).f 0 y • d i (R • y)
  have h := Measure.integral_comp_inv_smul_of_nonneg volume f hr.le
  rw [dim] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [physical_profile hr,f,smul_inv_smul₀ hr.ne']
  · exact (IsScalarTower.algebraMap_smul ℂ (R^4) (∫ y, f y)).symm

private def Hook.contracted (L Lstar A Astar Q : Op H) : Op H :=
  Complex.I • (ContinuousLinearMap.adjoint Lstar * (Q * A) -
    ContinuousLinearMap.adjoint Astar * (Q * L))

private theorem Hook.projected_comm (L Lstar A Astar Q : Op H)
    (hq : ContinuousLinearMap.adjoint Q * Q = Q) :
    commutator (Q * L) (Q * Lstar) (Q * A) (Q * Astar) =
      contracted L Lstar A Astar Q := by
  have adj (a b : Op H) : ContinuousLinearMap.adjoint (a * b) =
      ContinuousLinearMap.adjoint b * ContinuousLinearMap.adjoint a :=
    ContinuousLinearMap.adjoint_comp a b
  unfold commutator contracted
  rw [adj,adj,mul_assoc,mul_assoc (ContinuousLinearMap.adjoint Astar),
    ← mul_assoc (ContinuousLinearMap.adjoint Q) Q A,
    ← mul_assoc (ContinuousLinearMap.adjoint Q) Q L,hq]

private theorem Hook.strong_sum (L Lstar A Astar Q : Op H) (q : ℕ → Op H)
    (exhaust : ∀ v, Tendsto (fun n => ∑ j ∈ Finset.range n, q j v) atTop (𝓝 (v - Q v)))
    (v : H) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, contracted L Lstar A Astar (q j) v)
      atTop (𝓝 ((commutator L Lstar A Astar - contracted L Lstar A Astar Q) v)) := by
  have h := (((ContinuousLinearMap.adjoint Lstar).continuous.tendsto _).comp (exhaust (A v)) |>.sub
    (((ContinuousLinearMap.adjoint Astar).continuous.tendsto _).comp (exhaust (L v)))).const_smul
      Complex.I
  simp only [Function.comp_def,map_sum,map_sub] at h
  simp only [contracted,commutator,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,← Finset.smul_sum,Finset.sum_sub_distrib]
  convert h using 2
  rw [← smul_sub]
  congr 1
  abel

/-- Both orders of the commutator are restricted by the same projection.
These are single-insertion equations, independent of the Ward identity. -/
structure Hook.Views {M R h : ℝ} (b : Intermediate H cost R M h) (Q L Lstar A Astar : Op H)
    (p : Mollifier) (n : ℕ) : Prop where
  projection : ContinuousLinearMap.adjoint Q * Q = Q
  charge : b.L = Q * L
  chargeStar : b.Lstar = Q * Lstar
  insert : p.test b.D n = Q * A
  insertStar : p.test b.Dstar n = Q * Astar

private theorem Hook.Views.eq {M R h : ℝ} {b : Intermediate H cost R M h} {Q L Lstar A Astar : Op H}
    {p : Mollifier} {n : ℕ} (v : Views b Q L Lstar A Astar p n) :
    b.test p n = contracted L Lstar A Astar Q := by
  rw [Intermediate.test,v.charge,v.chargeStar,v.insert,v.insertStar,projected_comm _ _ _ _ _ v.projection]

variable {E : Type*} [Ring E] [Algebra ℝ E]

/-- Right-compressed operators and bounded product forms. Only one
external energy band is fixed here. No bound on an uncut field is used. -/
structure Hook.External (E H : Type*) [Ring E] [Algebra ℝ E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  right : E → Op H
  rightStar : E → Op H
  compress : E →ₗ[ℝ] Op H
  product : ∀ X Y, compress (X * Y) = ContinuousLinearMap.adjoint (rightStar X) * right Y

private theorem Hook.External.apply {T : I → I → Read E} {J : I → Read E} {P : I → E}
    {A : E} {ρ R : ℝ} (ex : External E H) (cons : Conserved T) (word : Word T J P A ρ)
    (hr : 0 < R) (hR : 2*ρ < R) (μ : I) (c : ℝ) :
    let L := field T J c (test (e μ) R)
    commutator (ex.right L) (ex.rightStar L) (ex.right A) (ex.rightStar A) =
      Complex.I • ex.compress (P μ * A - A * P μ) := by
  rw [← ward cons word hr hR μ c,map_sub,ex.product,ex.product]
  rfl


/-- Passing from a family of compact insertions on a common domain to
the upstream smeared identity. The spectral input is exhaustion of the
identity on vectors and projection formulas for individual insertions. -/
theorem Hook.smearedWard {T : I → I → Read E} {J : I → Read E} {P : I → E}
    {ρ R M K h A : ℝ} {m : ℕ} (μ : I) (c : ℝ) (p : Mollifier)
    (ex : External E H) (obs : ℕ → E) (F : X → Op H)
    (cons : Conserved T) (words : ∀ᶠ n in atTop, Word T J P (obs n) ρ)
    (hr : 0 < R) (hR : 2*ρ < R) (hh : 0 < h) (hK : 0 ≤ K)
    (hc : Continuous F) (hb : ∀ x, ‖F x‖ ≤ A)
    (translated : ∀ᶠ n in atTop, p.test F n =
      Complex.I • ex.compress (P μ * obs n - obs n * P μ))
    (low : Intermediate H cost R M 0)
    (high : ∀ j : ℕ, Intermediate H cost R (K * (2^j)^m) (h * 2^j))
    (Q : Op H) (q : ℕ → Op H)
    (exhaust : ∀ v, Tendsto (fun n => ∑ j ∈ Finset.range n, q j v) atTop (𝓝 (v - Q v)))
    (views : let L := field T J c (test (e μ) R)
             ∀ᶠ n in atTop,
             Views low Q (ex.right L) (ex.rightStar L)
               (ex.right (obs n)) (ex.rightStar (obs n)) p n ∧
             ∀ j, Views (high j) (q j) (ex.right L) (ex.rightStar L)
               (ex.right (obs n)) (ex.rightStar (obs n)) p n) :
    SmearedWard cost m R M K h (F 0) := by
  apply smeared_by_vectors p low high F hc hb hr hh hK cost_nonneg
  dsimp only at views
  filter_upwards [views,words,translated] with n hv hw ht
  intro v
  rw [ht,← ex.apply cons hw hr hR μ c,hv.1.eq]
  simp_rw [fun j => (hv.2 j).eq]
  exact strong_sum _ _ _ _ Q q exhaust v

/-- Data for one spectral interval stated for individual fields,
with physical (undilated) coordinates. -/
structure Hook.Samples (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R M h : ℝ) where
  d : Fin N → X → Op H
  ds : Fin N → X → Op H
  continuous : ∀ i, Continuous (d i)
  continuousStar : ∀ i, Continuous (ds i)
  bound : ∀ i x, ‖d i x‖ ≤ M
  boundStar : ∀ i x, ‖ds i x‖ ≤ M
  flow : 0 < h → ∀ i, TranslatedBlock (e 0) R M h (fun y => d i (R • y))
  flowStar : 0 < h → ∀ i, TranslatedBlock (e 0) R M h (fun y => ds i (R • y))

def Hook.Samples.band {R M h : ℝ} (d : Samples H R M h) (hr : 0 < R) (μ : I) (i : Fin N)
    :
    Intermediate H cost R M h where
  L := physical (test (e μ) R) d.d
  Lstar := physical (test (e μ) R) d.ds
  charge := by
    rw [physical_eq_block hr]
    exact chargeBlock μ (fun j y => d.bound j _) d.flow
  chargeStar := by
    rw [physical_eq_block hr]
    exact chargeBlock μ (fun j y => d.boundStar j _) d.flowStar
  D := d.d i
  Dstar := d.ds i
  cont := d.continuous i
  contStar := d.continuousStar i
  bound := d.bound i
  boundStar := d.boundStar i


omit [CompleteSpace H] in
theorem Hook.physical_integrable {f : Tensor} (hf : Compact f) (d : Fin N → X → Op H)
    (hc : ∀ i, Continuous (d i)) (i : Fin N) :
    Integrable (fun x => ((component f i).val x : ℂ) • d i x) := by
  have h : HasCompactSupport (component f i).val := hf _ _ _
  exact ((Complex.continuous_ofReal.comp (cd (component f i)).continuous).smul
    (hc i)).integrable_of_hasCompactSupport ((h.comp_left Complex.ofReal_zero).smul_right)

/-- Identification of bounded energy blocks with compact field smears
and individual mollified insertions. -/
structure Hook.Represents {R M h : ℝ} (d : Samples H R M h) (Q : Op H)
    (ex : External E H) (T : I → I → Read E) (J : I → Read E) (c : ℝ)
    (p : Mollifier) (obs : ℕ → E) (i : Fin N) : Prop where
  projection : ContinuousLinearMap.adjoint Q * Q = Q
  smear : ∀ f, Compact f → physical f d.d = Q * ex.right (field T J c f)
  smearStar : ∀ f, Compact f → physical f d.ds = Q * ex.rightStar (field T J c f)
  insert : ∀ n, p.test (d.d i) n = Q * ex.right (obs n)
  insertStar : ∀ n, p.test (d.ds i) n = Q * ex.rightStar (obs n)

private theorem Hook.Represents.views {T : I → I → Read E} {J : I → Read E} {c : ℝ}
    {R M h : ℝ} {d : Samples H R M h} {Q : Op H} {ex : External E H}
    {p : Mollifier} {obs : ℕ → E} {i : Fin N}
    (a : Represents d Q ex T J c p obs i) (hr : 0 < R) (μ : I) (n : ℕ) :
    let L := field T J c (test (e μ) R)
    Views (d.band hr μ i) Q (ex.right L) (ex.rightStar L)
      (ex.right (obs n)) (ex.rightStar (obs n)) p n := by
  have hf : Compact (test (e μ) R) := fun j k l => (test_regular hr (e μ) j k l).2
  exact ⟨a.projection,a.smear _ hf,a.smearStar _ hf,a.insert n,a.insertStar n⟩

/-- Upstream E2–E4 interface with the explicit profiles and actual
energy-slice smears, without a tested hook Ward or series premise. -/
theorem Hook.from_samples {T : I → I → Read E} {J : I → Read E} {P : I → E}
    {ρ R M K h A : ℝ} {m : ℕ} (μ : I) (i : Fin N) (c : ℝ) (p : Mollifier)
    (ex : External E H) (obs : ℕ → E) (F : X → Op H)
    (cons : Conserved T) (words : ∀ᶠ n in atTop, Word T J P (obs n) ρ)
    (hr : 0 < R) (hR : 2*ρ < R) (hh : 0 < h) (hK : 0 ≤ K)
    (hc : Continuous F) (hb : ∀ x, ‖F x‖ ≤ A)
    (translated : ∀ᶠ n in atTop, p.test F n =
      Complex.I • ex.compress (P μ * obs n - obs n * P μ))
    (low : Samples H R M 0)
    (high : ∀ j : ℕ, Samples H R (K * (2^j)^m) (h * 2^j))
    (Q : Op H) (q : ℕ → Op H)
    (exhaust : ∀ v, Tendsto (fun n => ∑ j ∈ Finset.range n, q j v) atTop (𝓝 (v - Q v)))
    (lo : Represents low Q ex T J c p obs i)
    (hi : ∀ j, Represents (high j) (q j) ex T J c p obs i) :
    SmearedWard cost m R M K h (F 0) :=
  smearedWard μ c p ex obs F cons words hr hR hh hK hc hb translated
    (low.band hr μ i) (fun j => (high j).band hr μ i) Q q exhaust
    (Eventually.of_forall fun n => ⟨lo.views hr μ n,fun j => (hi j).views hr μ n⟩)


/-- The final weak Ward input, with one and the same field and cutoff
on both sides. The Hamiltonian acts trivially on the vacuum. -/
theorem Hook.vacuum_ward {T : I → I → Read E} {J : I → Read E} {P : I → E}
    {A : E} {ρ R : ℝ} (ex : External E H) (Ω : H) (HP : Op H)
    (cons : Conserved T) (word : Word T J P A ρ)
    (vac : ex.right (P 0) Ω = 0)
    (ham : ex.compress (P 0 * A) Ω = HP (ex.right A Ω))
    (hr : 0 < R) (hR : 2*ρ < R) (c : ℝ) (v : H) :
    let L := field T J c (test (e 0) R)
    ⟪v, HP (ex.right A Ω)⟫_ℂ =
      ⟪ex.rightStar L v, ex.right A Ω⟫_ℂ - ⟪ex.rightStar A v, ex.right L Ω⟫_ℂ := by
  have h := congrArg (fun X => ex.compress X Ω) (ward cons word hr hR 0 c)
  dsimp only at h
  rw [map_sub,map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
      ham,ex.product,ex.product,ex.product,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,vac,map_zero,sub_zero] at h
  rw [← h,inner_sub_right,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]

def Hook.charge (T : I → I → Read E) (J : I → Read E) (c R : ℝ) :=
  field T J c (test (e 0) R)

/-- Recover the exact `ResolvedWard.ward` from the local theorem on
each word. The threshold may depend on the support of that word. -/
def Hook.resolved {α : Type*} (T : I → I → Read E) (J : I → Read E) (P : I → E)
    (c : ℝ) (A : α → E) (ρ : α → ℝ) (R : ℕ → ℝ)
    (ex : External E H) (Ω : H) (HP Pin Pout : Op H)
    (U : X → Op H) (d : Fin N → Op H)
    (cons : Conserved T) (words : ∀ i, Word T J P (A i) (ρ i))
    (vac : ex.right (P 0) Ω = 0)
    (ham : ∀ i, ex.compress (P 0 * A i) Ω = HP (ex.right (A i) Ω))
    (hr : Tendsto R atTop atTop)
    (low : ∀ n, LowSmear volume U (Pout.comp (ex.right (charge T J c (R n)))) Pin d)
    (lowStar : ∀ n, LowSmear volume U (Pout.comp (ex.rightStar (charge T J c (R n)))) Pin d)
    (high : HighResolution (fun n =>
        let L := ex.right (charge T J c (R n))
        L - Pout.comp L))
    (highStar : HighResolution (fun n =>
        let L := ex.rightStar (charge T J c (R n))
        L - Pout.comp L)) :
    ResolvedWard volume U Ω (fun i => ex.right (A i) Ω) Pin Pout HP d where
  L n := ex.right (charge T J c (R n))
  Lstar n := ex.rightStar (charge T J c (R n))
  Astar i := ex.rightStar (A i)
  low := low
  lowStar := lowStar
  high := high
  highStar := highStar
  ward := by
    intro i v
    filter_upwards [hr.eventually (eventually_gt_atTop 0),
      hr.eventually (eventually_gt_atTop (2*ρ i))] with n hn hn'
    exact vacuum_ward ex Ω HP cons (words i) vac (ham i) hn hn' c v

/-- The final compressed conclusion using the upstream spectral-tail
and cyclicity theorems on the concrete charge. -/
theorem Hook.zero_energy {α : Type*} (T : I → I → Read E) (J : I → Read E) (P : I → E)
    (c : ℝ) (A : α → E) (ρ : α → ℝ) (R : ℕ → ℝ)
    (ex : External E H) (Ω : H) (HP Pin Pout : Op H)
    (U : X → Op H) (d : Fin N → Op H)
    (cons : Conserved T) (words : ∀ i, Word T J P (A i) (ρ i))
    (vac : ex.right (P 0) Ω = 0)
    (ham : ∀ i, ex.compress (P 0 * A i) Ω = HP (ex.right (A i) Ω))
    (hr : Tendsto R atTop atTop)
    (low : ∀ n, LowSmear volume U (Pout.comp (ex.right (charge T J c (R n)))) Pin d)
    (lowStar : ∀ n, LowSmear volume U (Pout.comp (ex.rightStar (charge T J c (R n)))) Pin d)
    (high : HighResolution (fun n =>
        let L := ex.right (charge T J c (R n))
        L - Pout.comp L))
    (highStar : HighResolution (fun n =>
        let L := ex.rightStar (charge T J c (R n))
        L - Pout.comp L))
    (cyclic : Dense (↑(Submodule.span ℂ (Set.range (fun i => ex.right (A i) Ω))) : Set H))
    (zero : ∀ i, d i = 0) : HP = 0 :=
  (resolved T J P c A ρ R ex Ω HP Pin Pout U d cons words vac ham hr low lowStar high highStar
    ).toWardBand.zero_energy cyclic zero

end Hilbert

-- Kernel audit
#print axioms XuGap.Hook.closedB
#print axioms XuGap.Hook.divFirst
#print axioms XuGap.Hook.waveB
#print axioms XuGap.Hook.divLast
#print axioms XuGap.Hook.skewC
#print axioms XuGap.Hook.cyclicC
#print axioms XuGap.Hook.traceC
#print axioms XuGap.Hook.projected
#print axioms XuGap.Hook.plateauB
#print axioms XuGap.Hook.plateauW
#print axioms XuGap.Hook.plateauC
#print axioms XuGap.Hook.slabC
#print axioms XuGap.Hook.slabRemainder
#print axioms XuGap.Hook.cutoff_one
#print axioms XuGap.Hook.cutoff_zero
#print axioms XuGap.Hook.test_regular
#print axioms XuGap.Hook.Edge.spacelike
#print axioms XuGap.Hook.gate_mass
#print axioms XuGap.Hook.test_scale
#print axioms XuGap.Hook.orientation
#print axioms XuGap.Hook.axial_boundary
#print axioms XuGap.Hook.axial_local
#print axioms XuGap.Hook.stress_local
#print axioms XuGap.Hook.local_action
#print axioms XuGap.Hook.local_basis
#print axioms XuGap.Hook.field_map
#print axioms XuGap.Hook.ward
#print axioms XuGap.Hook.ward_i
#print axioms XuGap.Hook.stress_from_one
#print axioms XuGap.Hook.word_from_one
#print axioms XuGap.Hook.extend
#print axioms XuGap.Hook.field_congr
#print axioms XuGap.Hook.product_ward
#print axioms XuGap.Hook.E1
#print axioms XuGap.Hook.physical_profile
#print axioms XuGap.Hook.cost_nonneg
#print axioms XuGap.Hook.chargeBlock
#print axioms XuGap.Hook.E2
#print axioms XuGap.Hook.physical_eq_block
#print axioms XuGap.Hook.smearedWard
#print axioms XuGap.Hook.physical_integrable
#print axioms XuGap.Hook.from_samples
#print axioms XuGap.Hook.vacuum_ward
#print axioms XuGap.Hook.zero_energy

end XuGap
