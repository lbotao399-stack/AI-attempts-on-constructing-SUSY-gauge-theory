import XuGap.WeightVacuum

/-!
# Even field powers from the tensor law on polarized components
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable {m n : ℕ} {j : ℝ} {A : SpinSlots m n →ₗ[ℂ] V}

/-- The boost law acts on the extremal components only. -/
structure EvenSpinLaw (C : MultipletChart Z F) (j : ℝ) (A : SpinSlots m n →ₗ[ℂ] V) : Prop where
  even : ∀ X, C.HasParity false (A X)
  turn : ∀ z : ℂ, ∃ (u y : WeylPair) (T : SpinFrame Z u y) (f : V),
    spinRay u = unitNull z ∧ C.HasParity false f ∧ T.component C j (A (extremal m n z)) f

def MultipletChart.spinOrbit (C : MultipletChart Z F) (A : SpinSlots m n →ₗ[ℂ] V)
    (E : GapScale) : SpinSlots m n →ₗ[ℂ] Momentum → H →L[ℂ] H :=
  LinearMap.pi fun x => (J.fullShift E x).toLinearMap.comp
    ((LinearMap.proj (E:ℝ)).comp (C.full.comp A))

theorem MultipletChart.spinOrbit_apply (C : MultipletChart Z F) (A : SpinSlots m n →ₗ[ℂ] V)
    (E : GapScale) (X : SpinSlots m n) :
    C.spinOrbit A E X = fun x => J.fullShift E x (C.full (A X) E) := rfl

variable (a : EvenSpinLaw C j A) (hj : 0 < j) (P : CapLift Z.action)

include a hj in
theorem EvenSpinLaw.zero (X : SpinSlots m n) :
    C.point (A X) Z.fields.vacuum Z.fields.vacuum = 0 := by
  let M := (C.formAt Z.fields.vacuum Z.fields.vacuum).comp A
  have h : Submodule.span ℂ (extremal m n '' univ) ≤ LinearMap.ker M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,_,rfl⟩
    obtain ⟨u,y,T,f,_,_,d⟩ := a.turn z
    exact d.vacuum hj
  rw [extremal_span m n isOpen_univ univ_nonempty] at h
  exact h (Submodule.mem_top : X ∈ (⊤ : Submodule ℂ _))

include a P in
theorem EvenSpinLaw.directions :
    EvenDirections (C.spinOrbit A) (fun E => (E:ℝ)) j := by
  intro z
  obtain ⟨u,y,T,f,d,h,k⟩ := a.turn z
  rw [← d]
  exact k.even_direction P h

include a hj P in
theorem EvenSpinLaw.low (X : SpinSlots m n) : LowComponent C false (A X) (j+1) := by
  have h := a.even X
  refine ⟨h,by positivity,?_⟩
  by_cases he : Z.fields.parity (C.label false (A X)) = false
  · have hz := a.zero hj X
    rw [C.even_entry h.1] at hz
    have g (E : GapScale) : CenteredBand Z.translations (Z.fields.form (C.label false (A X)))
        (C.spinOrbit A E X) := Classical.choice (h.centered he hz E.property.1.le)
    obtain ⟨M,hM⟩ := even_centered (e := fun E : GapScale => (E:ℝ))
      (fun E => E.property.1) (fun E => E.property.2)
      (fun E Y => J.full_regular E.property.1.le (C.full (A Y) E))
      (a.directions P) X g (fun E => (J.shiftTransfer E.property.1.le (C.full (A X) E)).choose)
    refine ⟨M,fun E hp hu => ?_⟩
    have b := (hM ⟨E,hp,hu⟩).1
    change ‖J.fullShift E 0 (C.full (A X) E)‖ ≤ M * E^(j+1) at b
    rw [C.full_zero _ hp.le] at b
    exact b
  exact ⟨0,by simp [h.unmatched he]⟩

#print axioms XuGap.MultipletChart.spinOrbit_apply
#print axioms XuGap.EvenSpinLaw.zero
#print axioms XuGap.EvenSpinLaw.directions
#print axioms XuGap.EvenSpinLaw.low

end XuGap
