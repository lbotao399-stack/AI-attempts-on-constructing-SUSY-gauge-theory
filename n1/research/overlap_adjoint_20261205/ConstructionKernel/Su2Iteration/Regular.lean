import Su2Iteration.Active

/-! The active algebra is stable under insertion and every generator hit. Only continuous representatives on the physical support enter its bounds. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

def Regular (r : FixedRegulator) (P : SourcePolynomial r) : Prop :=
  ∃ Q : SourcePolynomial r, Observable r.geometry.n r.slots Q ∧ sameSource r P Q

variable {r : FixedRegulator} {P Q : SourcePolynomial r}

theorem regular_observable (h : Observable r.geometry.n r.slots P) : Regular r P :=
  ⟨_,h,fun _ _ => rfl⟩

theorem Regular.mul (h : Regular r P) (g : Regular r Q) :
    Regular r (fun U => P U * Q U) := by
  obtain ⟨X,hx,ex⟩ := h
  obtain ⟨Y,hy,ey⟩ := g
  exact ⟨_,hx.product hy,fun U hu => congrArg₂ (· * ·) (ex U hu) (ey U hu)⟩

theorem Regular.read (h : Regular r P) (m : ℝ) : Bounded r.geometry.n (testDensity r m P) := by
  obtain ⟨X,hx,ex⟩ := h
  let D := microscopic r m 1 (μ:=1) ⟨_,Presentation.unit _ _⟩
  have he : testDensity r m P = fun U => D.read U (X U) := by
    funext U
    by_cases hu : gaugeDensity r.beta U = 0
    · simp [D,microscopic_read,hu,testDensity]
    simp only [D,microscopic_read,Pi.one_apply,mul_one,testDensity,ex U hu]
  rw [he]
  exact hx.read D.read D.bounded

theorem observable_gen (F : Config n → Test (Slot l)) (h : Continuous F) :
    Observable n (Slot l) (fun U => gen (F U)) := by
  have he (U : Config n) : gen (F U) = ∑ i, (F U i) • gen ((1 : Op l) i) := by
    rw [gen_rows,Matrix.vecMul_one]
  simp only [he]
  exact Observable.sum Finset.univ _ fun i _ =>
    .mulScalar (bounded_continuous ((continuous_apply i).comp h)) (.const _)

theorem Regular.vary (h : Regular r P) : Regular r (fun U => variation (axialQ U) (P U)) := by
  obtain ⟨X,hx,ex⟩ := h
  refine ⟨fun U => variation (extendedAxial U) (X U),?_,?_⟩
  · apply Observable.sum Finset.univ
    intro i _
    exact (observable_gen _ ((continuous_apply i).comp continuous_extendedAxial)).product
      (hx.linear (fun _ => contractLeft (coordinate i)) (fun _ => .const _))
  intro U hu
  dsimp only
  rw [extendedAxial_eq r.beta U (physical_admitted hu),ex U hu]

theorem Bounded.minus {f g : Config n → ℂ} (h : Bounded n f) (b : Bounded n g) :
    Bounded n (fun U => f U - g U) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    h.add ((bounded_continuous (continuous_const (y:=(-1:ℂ)))).mul b)

end XuGap.Su2Construction.Block
end
