import XuGap.BallDerivative

/-!
# All iterated commutators of the actual smoothed operator
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D}
    [CompleteSpace H] (a : ObservationOrbit N) (p : FullPowerDomain N)

def ObservationOrbit.smear (f : TimeTest) : Module.End ℂ D :=
  ((a.linear f).comp D.subtype).codRestrict D (a.domain p f)

theorem ObservationOrbit.smear_val (f : TimeTest) (x : D) :
    (a.smear p f x : H) = a.average f x := rfl

theorem ObservationOrbit.smear_norm (f : TimeTest) (x : D) :
    ‖a.smear p f x‖ ≤ (∫ t, ‖f t‖) * ‖x‖ := a.bound f x

theorem ObservationOrbit.smear_deriv (k : PowerCore N) (f : TimeTest) :
    gradedAction N false (a.smear p f) = a.smear p (timeCommute f) := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [gradedAction_even,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    inner_sub_right,← k.symmetric,sub_eq_iff_eq_add']
  exact a.ibp f x y

theorem ObservationOrbit.iterate (k : PowerCore N) (f : TimeTest) (j : ℕ) :
    ((gradedAction N false)^j) (a.smear p f) = a.smear p (timeCommute^[j] f) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',Module.End.mul_apply,ih,a.smear_deriv p k,
      Function.iterate_succ_apply']

theorem ObservationOrbit.smooth (k : PowerCore N) (f : TimeTest) :
    SmoothContraction N (a.smear p f) := by
  intro j
  rw [a.iterate p k f j]
  exact ⟨_,integral_nonneg (fun _ => norm_nonneg _),a.smear_norm p _⟩

def HermitianOrbit (a : ObservationOrbit N) : Prop :=
  ∀ t x y, ⟪a.U t x,y⟫_ℂ = ⟪x,a.U t y⟫_ℂ

theorem ObservationOrbit.hermitian (k : HermitianOrbit a) (f : ContDiffBump (0:ℝ)) :
    HermitianCore (a.smear p (timeBump f)) := by
  intro x y
  change ⟪a.average (timeBump f) x,(y : H)⟫_ℂ = ⟪(x : H),a.average (timeBump f) y⟫_ℂ
  rw [← inner_conj_symm,a.weak,a.weak,← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  have e : conj (timeBump f t) = timeBump f t := Complex.conj_ofReal _
  rw [map_mul,e,inner_conj_symm,k]

#print axioms XuGap.ObservationOrbit.smear_val
#print axioms XuGap.ObservationOrbit.smear_norm
#print axioms XuGap.ObservationOrbit.smear_deriv
#print axioms XuGap.ObservationOrbit.iterate
#print axioms XuGap.ObservationOrbit.smooth
#print axioms XuGap.ObservationOrbit.hermitian

end XuGap
