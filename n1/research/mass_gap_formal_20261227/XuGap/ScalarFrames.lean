import XuGap.MeanWeight
import XuGap.ScalarBound

/-!
# The centered scalar from the retained current

Use the first descent on the entire small spectral band. Only the
current has positive boost weight. The scalar uses the direction
selected by its null derivative.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

structure ScalarFrame (C : MultipletChart Z F) (s : V) (u : WeylPair) where
  z : WeylPair
  unit : spinRay (conj z) 0 = 1
  first : F.rightHook.q z (F.rayCurrent u) = F.rightHook.direction s u (conj u)
  v : WeylPair
  frame : SpinFrame Z u v
  reference : V
  parity : C.HasParity true reference
  current : frame.component C (3/2) (F.rayCurrent u) reference

variable (a : ScalarFrame C s u)

theorem ScalarFrame.derivative (x : Momentum) :
    HasLineDerivAt ℝ (C.trajectory e s)
      (bandAct (Z.spinBandBar e (conj a.z)) true
        (C.trajectory e (F.rayCurrent u) x)) x (spinRay u) := by
  have b := C.line e.prop.1.le s u x
  rw [← a.first,C.polar_bar (F.current_odd u) _ e.prop.1.le,
    Z.shift_charge (Z.spin_family (conj a.z)).2 e.prop.1 true] at b
  exact b

include a in
theorem ScalarFrame.directions (A : CapLift Z.action) :
    ∃ K : ℝ, ∀ e : GapScale, Nonempty (ScalarDirection e K (spinRay u) (C.trajectory e s)) := by
  obtain ⟨K,g⟩ := a.current.odd_frames A a.parity
  refine ⟨K,fun e => ?_⟩
  obtain ⟨w⟩ := g e
  exact ⟨⟨_,_,(Z.spin_cost e.prop.1.le a.unit).2,Z.shell.regular _ _,
    fun x => a.derivative e x,w⟩⟩

theorem normalized_line (z : ℂ) : ∃ u, spinRay u = unitNull z := by
  have h := (nullChart_future z).1
  refine ⟨(↑((Real.sqrt (nullChart z 0))⁻¹) : ℂ) • spinLine z,?_⟩
  rw [spinRay_scale,spinRay_line,inv_pow,Real.sq_sqrt h.le]
  rfl

theorem MultipletChart.scalar_estimate (A : CapLift Z.action)
    (hs : C.HasParity false s) (hz : C.mean s = 0)
    (b : ∀ u : WeylPair, spinRay u 0 = 1 → Nonempty (ScalarFrame C s u)) :
    LowComponent C false s 2 := by
  have w (z : ℂ) : ∃ K : ℝ, ∀ e : GapScale,
      Nonempty (ScalarDirection e K (unitNull z) (C.trajectory e s)) := by
    obtain ⟨i,hi⟩ := normalized_line z
    obtain ⟨a⟩ := b i (by rw [hi,unitNull_time])
    rw [← hi]
    exact a.directions A
  obtain ⟨K,hK⟩ := scalar_centered (fun e : GapScale => e.prop.1) (fun e => e.prop.2)
    (T := fun _ => Z.translations) (G := fun _ => J.resolution.pieces)
    (F := fun _ => Z.fields.form (C.label false s)) (σ := fun e => C.trajectory e s)
    (fun e => hs.1.centered_band e hz) (fun e => C.trajectory_band e s) w
  refine ⟨hs,by norm_num,K,fun E he hu => ?_⟩
  let e : GapScale := ⟨E,he,hu⟩
  rw [← show C.trajectory e s 0 = C.full s E from C.trajectory_zero e s,
    show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact (hK e).1

#print axioms XuGap.ScalarFrame.derivative
#print axioms XuGap.ScalarFrame.directions
#print axioms XuGap.normalized_line
#print axioms XuGap.MultipletChart.scalar_estimate

end XuGap
