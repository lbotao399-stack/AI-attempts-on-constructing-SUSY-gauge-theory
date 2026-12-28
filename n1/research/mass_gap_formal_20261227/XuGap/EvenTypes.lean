import XuGap.EvenOrbit
import XuGap.FieldPowers

/-!
# Powers for sums of covariant tensor components

All components use the energy projection of the original continuum
sector. The reference frames and constants can vary with the summand.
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

def MultipletChart.evenTypes (C : MultipletChart Z F) (j : ℝ) : Submodule ℂ V :=
  Submodule.span ℂ {s | C.HasParity false s ∧
    ∃ (m n : ℕ) (G : SpinSlots m n →ₗ[ℂ] V),
      C.EvenOrbit j G ∧ s ∈ LinearMap.range G}

theorem MultipletChart.EvenOrbit.mem {G : SpinSlots m n →ₗ[ℂ] V}
    (a : C.EvenOrbit j G) (x : SpinSlots m n) (b : C.HasParity false (G x)) :
    G x ∈ C.evenTypes j :=
  Submodule.subset_span ⟨b,m,n,G,a,x,rfl⟩

theorem MultipletChart.even_bound (C : MultipletChart Z F) (A : CapLift Z.action)
    (hj : 0 < j) : C.evenTypes j ≤ C.power false (j+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨hs,_,_,G,a,x,rfl⟩
  exact ⟨hs,a.bound A hj x hs.1⟩

def MultipletChart.vectorSpace (C : MultipletChart Z F) := C.evenTypes 1

def MultipletChart.descendants (C : MultipletChart Z F) : Submodule ℂ V :=
  Submodule.span ℂ {a | ∃ s ∈ C.vectorSpace, ∃ i, a = F.bar i s}

def MultipletChart.curlSpace (C : MultipletChart Z F) : Submodule ℂ V :=
  C.evenTypes 2 ⊔ Submodule.span ℂ {b |
    (∃ a ∈ C.descendants, ∃ i, b = F.Q i a) ∨
    (∃ s ∈ C.vectorSpace, ∃ i k, b = F.deriv i k s)}

theorem MultipletChart.vector_power (C : MultipletChart Z F) (A : CapLift Z.action) :
    C.vectorSpace ≤ C.power false 2 := by
  simpa only [vectorSpace,one_add_one_eq_two] using
    C.even_bound A (show (0:ℝ) < 1 by norm_num)

theorem MultipletChart.descendant_power (C : MultipletChart Z F) (A : CapLift Z.action) :
    C.descendants ≤ C.power true (5/2) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,i,rfl⟩
  rw [show (5:ℝ)/2 = 2+1/2 by norm_num]
  exact MultipletChart.bar_power (C.vector_power A hs) i

theorem MultipletChart.curl_power (C : MultipletChart Z F) (A : CapLift Z.action) :
    C.curlSpace ≤ C.power false 3 := by
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · rw [show (3:ℝ) = 2+1 by norm_num]
    exact C.even_bound A (by norm_num)
  rintro _ (⟨a,ha,i,rfl⟩|⟨s,hs,i,k,rfl⟩)
  · rw [show (3:ℝ) = 5/2+1/2 by norm_num]
    exact MultipletChart.Q_power (C.descendant_power A ha) i
  rw [show (3:ℝ) = 2+1 by norm_num]
  exact MultipletChart.deriv_power (C.vector_power A hs) i k

#print axioms XuGap.MultipletChart.EvenOrbit.mem
#print axioms XuGap.MultipletChart.even_bound
#print axioms XuGap.MultipletChart.vector_power
#print axioms XuGap.MultipletChart.descendant_power
#print axioms XuGap.MultipletChart.curl_power

end XuGap
