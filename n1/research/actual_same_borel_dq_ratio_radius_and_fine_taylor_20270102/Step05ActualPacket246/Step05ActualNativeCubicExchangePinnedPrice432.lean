import Step05ActualNativeTensorForcePinPrice432
import Step05ActualNativeRectangularWeightedAdd432

/-! Exact original quartic exchange contraction after cubic force
has been rooted at its internal physical joint slot. One external
numbered leg may be pinned on either side of the inverse bridge.
The price uses the actual weighted inverse row/column, not the
number of physical sites or a newly fitted inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
variable {X I J:Type}[PseudoMetricSpace X][Fintype I][Fintype J][DecidableEq J]

def rawTopNativeCubicExchangeTensor432(F:I→J→J→ℝ)(G:Matrix I I ℝ)(i:I)(a b c d:J):ℝ:=
  ∑j:I,F i a b*G i j*F j c d

def rawTopNativeCubicForceWeight432(i0:I→X)(j0:J→X)(ρ:ℝ)(F:I→J→J→ℝ)(i:I)(a b:J):ℝ:=
  |F i a b| *Real.exp (ρ*dist (i0 i) (j0 a))*Real.exp (ρ*dist (i0 i) (j0 b))

def rawTopNativeCubicExchangeWeight432(i0:I→X)(j0:J→X)(ρ:ℝ)(F:I→J→J→ℝ)(G:Matrix I I ℝ)
    (i:I)(a b c d:J):ℝ:=
  |rawTopNativeCubicExchangeTensor432 F G i a b c d| *
    Real.exp (ρ*dist (i0 i) (j0 a))*Real.exp (ρ*dist (i0 i) (j0 b))*
    Real.exp (ρ*dist (i0 i) (j0 c))*Real.exp (ρ*dist (i0 i) (j0 d))

theorem rawTopNativeCubicExchangeWeightedPoint432(i0:I→X)(j0:J→X)(ρ:ℝ)(hρ:0≤ρ)
    (F:I→J→J→ℝ)(G:Matrix I I ℝ)(i:I)(a b c d:J):
    rawTopNativeCubicExchangeWeight432 i0 j0 ρ F G i a b c d≤
      ∑j:I,rawTopNativeCubicForceWeight432 i0 j0 ρ F i a b*
        rawTopNativeRectWeight432 i0 i0 (2*ρ) G i j*
        rawTopNativeCubicForceWeight432 i0 j0 ρ F j c d:=by
  unfold rawTopNativeCubicExchangeWeight432 rawTopNativeCubicExchangeTensor432
  have he(v:J)(j:I):Real.exp (ρ*dist (i0 i) (j0 v))≤
      Real.exp (ρ*dist (i0 i) (i0 j))*Real.exp (ρ*dist (i0 j) (j0 v)):=by
    rw [←Real.exp_add,←mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hρ)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (Real.exp_nonneg _)) (Real.exp_nonneg _))
      (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans ?_
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_mul]
  unfold rawTopNativeCubicForceWeight432 rawTopNativeRectWeight432
  have hh:=mul_le_mul (he c j) (he d j) (Real.exp_nonneg _) (by positivity)
  rw [show 2*ρ*dist (i0 i) (i0 j)=ρ*dist (i0 i) (i0 j)+ρ*dist (i0 i) (i0 j) by ring,Real.exp_add]
  calc
    _=(|F i a b| *|G i j| *|F j c d| *Real.exp (ρ*dist (i0 i) (j0 a))*Real.exp (ρ*dist (i0 i) (j0 b)))*
      (Real.exp (ρ*dist (i0 i) (j0 c))*Real.exp (ρ*dist (i0 i) (j0 d))):=by ring
    _≤_:= (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

theorem rawTopNativeCubicExchangeFubini432 {I J:Type}[Fintype I][Fintype J]
    (W:I→J→J→ℝ)(U:I→I→ℝ)(i:I)(a b:J):
    (∑c:J,∑d:J,∑j:I,W i a b*U i j*W j c d)=
      W i a b*(∑j:I,U i j*(∑c:J,∑d:J,W j c d)):=by
  calc
    _=∑c:J,∑j:I,∑d:J,W i a b*U i j*W j c d:=Finset.sum_congr rfl (fun c _=>Finset.sum_comm)
    _=∑j:I,∑c:J,∑d:J,W i a b*U i j*W j c d:=Finset.sum_comm
    _=_:=by simp_rw [Finset.mul_sum,mul_assoc]

theorem rawTopNativeCubicExchangeRootCap432(i0:I→X)(j0:J→X)(ρ:ℝ)(hρ:0≤ρ)
    (F:I→J→J→ℝ)(G:Matrix I I ℝ)(B C:ℝ)(hB:0≤B)(hC:0≤C)
    (hF:∀i,∑a:J,∑b:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F i a b≤B)
    (hG:∀i,∑j:I,rawTopNativeRectWeight432 i0 i0 (2*ρ) G i j≤C)(i:I):
    (∑a:J,∑b:J,∑c:J,∑d:J,rawTopNativeCubicExchangeWeight432 i0 j0 ρ F G i a b c d)≤B*C*B:=by
  let W:=rawTopNativeCubicForceWeight432 i0 j0 ρ F
  let U:=rawTopNativeRectWeight432 i0 i0 (2*ρ) G
  have hW:∀i a b,0≤W i a b:=fun _ _ _=>by unfold W rawTopNativeCubicForceWeight432;positivity
  have hU:∀i j,0≤U i j:=fun _ _=>by unfold U rawTopNativeRectWeight432;positivity
  calc
    _≤∑a:J,∑b:J,∑c:J,∑d:J,∑j:I,W i a b*U i j*W j c d:=by
      exact Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun b _=>Finset.sum_le_sum fun c _=>Finset.sum_le_sum fun d _=>
        rawTopNativeCubicExchangeWeightedPoint432 i0 j0 ρ hρ F G i a b c d
    _=∑a:J,∑b:J,W i a b*(∑j:I,U i j*(∑c:J,∑d:J,W j c d)):=by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact rawTopNativeCubicExchangeFubini432 W U i a b
    _≤∑a:J,∑b:J,W i a b*(C*B):=by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ (hW _ _ _)
      refine (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hF j) (hU _ _))).trans ?_
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hG i) hB
    _≤_:=by
      simp_rw [←Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (hF i) (mul_nonneg hC hB)).trans_eq (by ring)
theorem rawTopNativeCubicExchangePinnedLeft432(i0:I→X)(j0:J→X)(ρ:ℝ)(hρ:0≤ρ)
    (F:I→J→J→ℝ)(G:Matrix I I ℝ)(B C P:ℝ)(hB:0≤B)(hC:0≤C)
    (hF:∀i,∑a:J,∑b:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F i a b≤B)
    (hPin:∀a:J,∑i:I,∑b:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F i a b≤P)
    (hG:∀i,∑j:I,rawTopNativeRectWeight432 i0 i0 (2*ρ) G i j≤C)(a:J):
    (∑i:I,∑b:J,∑c:J,∑d:J,rawTopNativeCubicExchangeWeight432 i0 j0 ρ F G i a b c d)≤P*C*B:=by
  let W:=rawTopNativeCubicForceWeight432 i0 j0 ρ F
  let U:=rawTopNativeRectWeight432 i0 i0 (2*ρ) G
  have hW:∀i a b,0≤W i a b:=fun _ _ _=>by unfold W rawTopNativeCubicForceWeight432;positivity
  have hU:∀i j,0≤U i j:=fun _ _=>by unfold U rawTopNativeRectWeight432;positivity
  calc
    _≤∑i:I,∑b:J,∑c:J,∑d:J,∑j:I,W i a b*U i j*W j c d:=by
      exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun b _=>Finset.sum_le_sum fun c _=>Finset.sum_le_sum fun d _=>
        rawTopNativeCubicExchangeWeightedPoint432 i0 j0 ρ hρ F G i a b c d
    _=∑i:I,∑b:J,W i a b*(∑j:I,U i j*(∑c:J,∑d:J,W j c d)):=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro b _
      exact rawTopNativeCubicExchangeFubini432 W U i a b
    _≤∑i:I,∑b:J,W i a b*(C*B):=by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ (hW _ _ _)
      refine (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hF j) (hU _ _))).trans ?_
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hG i) hB
    _≤_:=by
      simp_rw [←Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (hPin a) (mul_nonneg hC hB)).trans_eq (by ring)

theorem rawTopNativeCubicExchangePinnedRight432(i0:I→X)(j0:J→X)(ρ:ℝ)(hρ:0≤ρ)
    (F:I→J→J→ℝ)(G:Matrix I I ℝ)(B C P:ℝ)(hB:0≤B)(hC:0≤C)
    (hF:∀i,∑a:J,∑b:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F i a b≤B)
    (hPin:∀c:J,∑j:I,∑d:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F j c d≤P)
    (hG:∀j,∑i:I,rawTopNativeRectWeight432 i0 i0 (2*ρ) G i j≤C)(c:J):
    (∑i:I,∑a:J,∑b:J,∑d:J,rawTopNativeCubicExchangeWeight432 i0 j0 ρ F G i a b c d)≤P*C*B:=by
  let W:=rawTopNativeCubicForceWeight432 i0 j0 ρ F
  let U:=rawTopNativeRectWeight432 i0 i0 (2*ρ) G
  have hW:∀i a b,0≤W i a b:=fun _ _ _=>by unfold W rawTopNativeCubicForceWeight432;positivity
  have hU:∀i j,0≤U i j:=fun _ _=>by unfold U rawTopNativeRectWeight432;positivity
  calc
    _≤∑i:I,∑a:J,∑b:J,∑d:J,∑j:I,W i a b*U i j*W j c d:=by
      exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun b _=>Finset.sum_le_sum fun d _=>
        rawTopNativeCubicExchangeWeightedPoint432 i0 j0 ρ hρ F G i a b c d
    _=∑j:I,∑d:J,W j c d*(∑i:I,U i j*(∑a:J,∑b:J,W i a b)):=by
      let E:I×(J×(J×(J×I)))≃I×(J×(I×(J×J))) := {
        toFun x:=(x.2.2.2.2,x.2.2.2.1,x.1,x.2.1,x.2.2.1)
        invFun x:=(x.2.2.1,x.2.2.2.1,x.2.2.2.2,x.2.1,x.1)
        left_inv x:=by rcases x with ⟨i,a,b,d,j⟩;rfl
        right_inv x:=by rcases x with ⟨j,d,i,a,b⟩;rfl}
      have he:=Fintype.sum_equiv E
        (fun x:I×(J×(J×(J×I)))=>W x.1 x.2.1 x.2.2.1*U x.1 x.2.2.2.2*W x.2.2.2.2 c x.2.2.2.1)
        (fun x:I×(J×(I×(J×J)))=>W x.1 c x.2.1*U x.2.2.1 x.1*W x.2.2.1 x.2.2.2.1 x.2.2.2.2)
        (fun x=>by dsimp [E];ring)
      simp only [Fintype.sum_prod_type] at he
      rw [he]
      simp_rw [Finset.mul_sum,mul_assoc]
    _≤∑j:I,∑d:J,W j c d*(C*B):=by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_left _ (hW _ _ _)
      refine (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hF i) (hU _ _))).trans ?_
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hG j) hB
    _≤_:=by
      simp_rw [←Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (hPin c) (mul_nonneg hC hB)).trans_eq (by ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicExchangeWeightedPoint432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicExchangeRootCap432

#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicExchangePinnedLeft432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicExchangePinnedRight432
