import LoFirstEnd

/-!
# Dense differentiable vectors obtained by averaging the boost alone
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzFirst
namespace LorentzScalar
variable {T : Theory}

def Regular (T : Theory) (v : T.H) : Prop :=
  ∃ w : T.H, HasDerivAt (fun s : ℝ => T.U.lor (boost s) v) w 0

theorem smooth_segment (T : Theory) (v : T.H) (b : ℝ) :
    Regular T (segment T (fun x => T.U.lor (boost x) v) b 0) := by
  let G := fun x => T.U.lor (boost x) v
  have c : Continuous G := (T.U.lor_continuous v).comp boost_cont
  refine ⟨_,(segment_deriv (T := T) c b 0).congr_of_eventuallyEq ?_⟩
  apply Eventually.of_forall
  intro s
  let L := (T.U.lor (boost s)).toContinuousLinearEquiv.toContinuousLinearMap
  change L (segment T G b 0) = segment T G b s
  have e : (fun x => L (G x)) = fun x => G (s+x) := by
    funext x
    dsimp [G,L]
    rw [boost_add,map_mul]
    rfl
  unfold LorentzFirst.segment
  rw [← L.intervalIntegral_comp_comm (c.intervalIntegrable _ _),e,
    intervalIntegral.integral_comp_add_left,add_zero,zero_add]

theorem regular_dense (T : Theory) : Dense {v | Regular T v} := by
  intro v
  let G := fun x => T.U.lor (boost x) v
  have c : Continuous G := (T.U.lor_continuous v).comp boost_cont
  have j := (uniform (T := T) (δ := 1) one_pos c).tendsto_at
    (Metric.mem_ball_self (half_pos one_pos))
  have z : continuation T G 0 = v := by simp [continuation,G,boost_zero]
  rw [z] at j
  apply mem_closure_of_tendsto j
  apply Eventually.of_forall
  intro b
  have e : average T G b 0 = ((b⁻¹:ℝ):ℂ) • segment T G b 0 := by
    simp [LorentzFirst.average,continuation,boost_zero]
  rw [e]
  obtain ⟨w,h⟩ := smooth_segment T v b
  exact ⟨_,by simpa only [map_smul] using h.const_smul ((b⁻¹:ℝ):ℂ)⟩

#print axioms LorentzScalar.Regular
#print axioms LorentzScalar.smooth_segment
#print axioms LorentzScalar.regular_dense
end LorentzScalar
