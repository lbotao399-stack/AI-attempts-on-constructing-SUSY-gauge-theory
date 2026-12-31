import XuGap.KernelLimit
import XuGap.KernelOrder
import XuGap.PhysicalPoint

/-!
# Damping an arbitrary local coefficient by an energy power

Split a local label into the two graded fields. Their ordinary
energy bounds give polynomial growth of the whole cut operator.
The coherent growth theorem then realizes it by a bounded kernel.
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

variable {c : ℝ} {m n : ℕ} {s v : V}

theorem MultipletChart.label_growth (v : V) : ∃ m K, SliceGrowth (C.full v) m K := by
  have a := (Z.pointApprox (C.label false v) physicalUnit zero_lt_one).poly
  have b := (Z.pointApprox (C.label true v) physicalUnit zero_lt_one).poly
  have e : C.full v =
      Z.pointSlice (C.label false v) physicalUnit + Z.pointSlice (C.label true v) physicalUnit := by
    funext c
    simp only [C.split,Pi.add_apply,ContinuumSector.pointSlice,physicalUnit,mul_one]
    rfl
  rw [e]
  exact ⟨_,_,a.add b⟩

theorem MultipletChart.local_kernel (v : V) :
    ∃ m K, ∀ c, 0 < c → J.restore m K c = C.full v c := by
  obtain ⟨m,K,k⟩ := C.label_growth v
  obtain ⟨A,_,e,_⟩ := k.realize (C.full_coherent v)
  exact ⟨_,A,e⟩

end XuGap
