import XuGap.PointLorentz

/-! Contracting the two current slots gives the polarized anomaly column in either orientation. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V : Type} [AddCommGroup V] [Module ℂ V] (A : HookFrame V)

theorem hook_anomaly_column (u x y : WeylPair) :
    spinEval y A.Q (spinEval x (fun i => A.j i u)) -
      spinEval x A.Q (spinEval y (fun i => A.j i u)) =
    (x 0 * y 1 - y 0 * x 1) • A.q u A.X := by
  simp only [HookFrame.j,HookFrame.q,spinEval,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply]
  linear_combination (norm := module)
    ((x 0*y 1 - y 0*x 1)*u 0) • A.adj 0 + ((x 0*y 1 - y 0*x 1)*u 1) • A.adj 1

theorem hook_anomaly_rotation (T : Module.End ℂ V) (M N : Module.End ℂ WeylPair)
    (hM : unitSpin M)
    (hQ : ∀ u v, T (spinEval u A.Q v) = spinEval (M u) A.Q (T v))
    (hJ : ∀ u d, T (spinEval u (fun i => A.j i d)) =
      spinEval (M u) (fun i => A.j i (N d))) (d : WeylPair) :
    T (A.q d A.X) = A.q (N d) A.X := by
  have h := hook_anomaly_column A d (spinUnit 0) (spinUnit 1)
  rw [show spinUnit 0 0 * spinUnit 1 1 - spinUnit 1 0 * spinUnit 0 1 = 1 by
    simp [spinUnit,Pi.single_apply], one_smul] at h
  rw [← h,map_sub,hQ,hQ,hJ,hJ,hook_anomaly_column]
  exact (congrArg (fun c : ℂ => c • A.q (N d) A.X) hM).trans (one_smul _ _)

theorem hook_stationary {v : V} (T : Module.End ℂ V)
    (M N : Module.End ℂ WeylPair) (hm : Function.Surjective M) (hn : Function.Surjective N)
    (ha : ∀ u x, T (spinEval u A.Q x) = spinEval (M u) A.Q (T x))
    (hb : ∀ u x, T (A.q u x) = A.q (N u) (T x))
    (hc : ∀ i, A.Q i v = 0) (hd : ∀ u, T (A.q u v) = A.q (N u) v)
    (i j : Fin 2) : A.d i j (T v - v) = 0 := by
  obtain ⟨x,hx⟩ := hm (spinUnit i)
  obtain ⟨y,hy⟩ := hn (spinUnit j)
  have l := ha x v
  rw [hx,show spinEval (spinUnit i) A.Q = A.Q i from spinColumn_unit A.Q i] at l
  have r := (hb y v).symm.trans (hd y)
  rw [hy,A.q_unit] at r
  have e : A.Q i (T v) = 0 := by
    rw [← l]
    simp [spinEval,hc]
  apply smul_right_injective V (show (2:ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [← A.mixed,map_sub (A.Q i),e,hc,sub_self,map_zero,map_sub (A.bar j),r,sub_self,
    map_zero,add_zero,smul_zero]

#print axioms XuGap.NativeSchwartz.hook_anomaly_column
#print axioms XuGap.NativeSchwartz.hook_anomaly_rotation
#print axioms XuGap.NativeSchwartz.hook_stationary
end XuGap.NativeSchwartz
