import XuGap.CyclicRemainder

/-!
# One finite control measure for a sequence of generators

An s-finite sum over the pivots only is replaced by an equivalent
finite measure. All pointwise readings remain algebraically linear.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {J : JointSpectrum H} {u : ℕ → H}
    {μ : Measure Momentum}

structure CyclicFrame (J : JointSpectrum H) (u : ℕ → H) (μ : Measure Momentum) where
  dominates : ∀ n, J.vectorMeasure (J.pivot u n) ≪ μ
  sectionAt : ∀ n, ScalarSection (J.vectorMeasure (J.pivot u n))

theorem JointSpectrum.cyclic_frame (J : JointSpectrum H) (u : ℕ → H) :
    ∃ μ, IsFiniteMeasure μ ∧ Nonempty (CyclicFrame J u μ) := by
  let ν := fun n => J.vectorMeasure (J.pivot u n)
  letI : ∀ n, IsFiniteMeasure (ν n) := fun _ => J.vector_finite _
  obtain ⟨μ,hm,h,_⟩ := exists_isFiniteMeasure_absolutelyContinuous (Measure.sum ν)
  refine ⟨μ,hm,⟨?_,fun _ => Classical.choice (scalar_section _)⟩⟩
  intro n A hA
  exact Measure.sum_apply_eq_zero.mp (h hA) n

variable (D : CyclicFrame J u μ)

def CyclicFrame.value (n : ℕ) : H →ₗ[ℂ] Momentum → ℂ :=
  let y := J.pivot u n
  let L := (J.scalarLift y (D.sectionAt n)).comp (J.remainder u n).toLinearMap
  LinearMap.pi (fun k => scalarWeight (J.vectorMeasure y) μ k •
    ((LinearMap.proj k).comp L))

theorem CyclicFrame.value_spec (n : ℕ) (x : H) (k : Momentum) :
    D.value n x k = scalarWeight (J.vectorMeasure (J.pivot u n)) μ k *
      J.scalarLift (J.pivot u n) (D.sectionAt n) (J.remainder u n x) k := rfl

theorem CyclicFrame.meas (n : ℕ) (x : H) : Measurable (D.value n x) :=
  (scalarWeight_measurable _ _).mul
    ((D.sectionAt n).meas (J.scalarPart (J.pivot u n) (J.remainder u n x)))

theorem CyclicFrame.vanish {n : ℕ} {x : H} (hx : J.remainder u n x = 0) :
    D.value n x = 0 := by
  ext k
  simp only [D.value_spec,hx,map_zero,Pi.zero_apply,mul_zero]

variable [IsFiniteMeasure μ]

theorem CyclicFrame.density (n : ℕ) (x : H) :
    J.vectorMeasure (J.remainder u n x) = J.vectorMeasure (J.remainder u (n+1) x) +
      spectralDensity μ (fun k => ‖D.value n x k‖^2) := by
  let y := J.pivot u n
  letI := J.vector_finite y
  rw [J.remainder_succ,J.split_measure y (J.remainder u n x),
    J.part_density y (D.sectionAt n)]
  exact congrArg (_ + ·) (scalarWeight_density (D.dominates n)
    ((D.sectionAt n).meas (J.scalarPart y (J.remainder u n x))))

theorem CyclicFrame.intertwine (n : ℕ) (x : H) {f} (hf : BoundedSymbol f) :
    ∀ᵐ k ∂μ, D.value n (J.read f x) k = f (splitPosition k) * D.value n x k := by
  let y := J.pivot u n
  letI := J.vector_finite y
  have a := J.scalar_lift_mul y (D.sectionAt n) (J.remainder u n x) hf
  have b := scalarWeight_ae (D.dominates n)
    (a := J.scalarLift y (D.sectionAt n) (J.read f (J.remainder u n x)))
    (b := fun k => f (splitPosition k) * J.scalarLift y (D.sectionAt n)
      (J.remainder u n x) k) a
  filter_upwards [b] with k hk
  rw [D.value_spec,D.value_spec,J.remainder_read u n x hf]
  exact hk.trans (mul_left_comm _ _ _)

#print axioms XuGap.JointSpectrum.cyclic_frame
#print axioms XuGap.CyclicFrame.value_spec
#print axioms XuGap.CyclicFrame.meas
#print axioms XuGap.CyclicFrame.vanish
#print axioms XuGap.CyclicFrame.density
#print axioms XuGap.CyclicFrame.intertwine

end XuGap
