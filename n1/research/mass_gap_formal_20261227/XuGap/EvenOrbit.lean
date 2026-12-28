import XuGap.MeanWeight
import XuGap.CenteredBoost

/-!
# Positive-weight Lorentz orbits at a point

The extremal law concerns a single smooth point form in every
direction. The comparison component may depend on the direction,
but stays fixed for the full range of energies.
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

def MultipletChart.EvenOrbit (C : MultipletChart Z F) (j : ℝ)
    (G : SpinSlots m n →ₗ[ℂ] V) : Prop :=
  ∀ z : ℂ, ∃ (u v : WeylPair) (T : SpinFrame Z u v) (f : V),
    spinRay u = unitNull z ∧ C.HasParity false f ∧
      T.component C j (G (extremal m n z)) f

variable {G : SpinSlots m n →ₗ[ℂ] V}

theorem MultipletChart.EvenOrbit.centered (a : C.EvenOrbit j G) (hj : 0 < j)
    (b : SpinSlots m n) : C.mean (G b) = 0 := by
  have d : Submodule.span ℂ (extremal m n '' univ) ≤ LinearMap.ker (C.mean.comp G) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,_,rfl⟩
    obtain ⟨_,_,_,_,_,_,h⟩ := a z
    exact h.zero_mean hj
  rw [extremal_span _ _ isOpen_univ univ_nonempty] at d
  exact d Submodule.mem_top

theorem MultipletChart.EvenOrbit.frames (a : C.EvenOrbit j G) (A : CapLift Z.action) :
    EvenDirections (fun e => (C.trajectory e).comp G) (fun e : GapScale => (e:ℝ)) j := by
  intro z
  obtain ⟨u,v,T,f,h,hf,b⟩ := a z
  rw [← h]
  exact b.even_frames A hf

theorem MultipletChart.EvenOrbit.bound (a : C.EvenOrbit j G) (A : CapLift Z.action)
    (hj : 0 < j) (b : SpinSlots m n) (hp : SingleParity F false (G b)) :
    ∃ K : ℝ, ∀ E : ℝ, 0 < E → E ≤ 1 → ‖C.full (G b) E‖ ≤ K * E^(j+1) := by
  obtain ⟨K,hK⟩ := even_centered (fun e : GapScale => e.prop.1)
    (fun e => e.prop.2) (fun _ _ => Z.shell.regular _ _) (a.frames A) b
    (T := fun _ => Z.translations) (E := fun _ => J.resolution.pieces)
    (F := fun _ => Z.fields.form (C.label false (G b)))
    (fun e => hp.centered_band e (a.centered hj b)) (fun e => C.trajectory_band e (G b))
  refine ⟨K,fun E he hu => ?_⟩
  let e : GapScale := ⟨E,he,hu⟩
  rw [← show C.trajectory e (G b) 0 = C.full (G b) E from C.trajectory_zero e (G b)]
  exact (hK e).1

#print axioms XuGap.MultipletChart.EvenOrbit.centered
#print axioms XuGap.MultipletChart.EvenOrbit.frames
#print axioms XuGap.MultipletChart.EvenOrbit.bound

end XuGap
