import XuGap.VelocityCurl
import XuGap.PrimitiveTypes
import XuGap.ScalarVariation

/-!
# The moving site with its constructed even primitive

Keep only the special dotted curl identity in the input frame.
Membership in the weight-two tensor space implies the correct power
for the special entry. The other entries use the mixed formula.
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

variable {l b : V} {z : WeylPair}
variable {d t y' : WeylPair} (a : ScalarSource C s l)

theorem MultipletChart.axialVector.slotB (h : C.axialVector) (hb : b ∈ C.evenTypes 2)
    (d z : WeylPair) (i : Fin 2) (y : WeylPair) (k : Fin 2) :
    F.slotB d z b i y k ∈ C.curlSpace := by
  apply C.curlSpace.add_mem
  · apply C.curlSpace.smul_mem
    apply (le_sup_left : C.evenTypes 2 ≤ C.curlSpace)
    unfold altEntry
    split_ifs
    · exact (C.evenTypes 2).zero_mem
    · exact hb
    exact (C.evenTypes 2).neg_mem hb
  exact C.curlSpace.smul_mem _ (h.mixed _ _ _)

theorem MultipletChart.axialVector.velocityB (h : C.axialVector) (hb : b ∈ C.evenTypes 2)
    (u z : WeylPair) (w : Momentum) : F.velocityB u z b w ∈ C.curlSpace := by
  apply C.curlSpace.sum_mem
  intro i _
  apply C.curlSpace.smul_mem
  apply pauli_mem
  intro j
  exact spin_mem C.curlSpace (fun k => h.slotB hb _ _ j.1 (spinUnit j.2) k) u

include a in
theorem ScalarSource.motion (g : F.Special (conj u) z b)
    (hz : dottedDet (conj u) z = 1) (x : Spatial)
    (p : SingleParity F false (F.velocityB u z b (spaceVector x))) :
    MovingSite F x u z s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u))
      (F.velocityB u z b (spaceVector x)) := by
  refine ⟨a.scalar.1,F.current_odd _,F.oneForm_odd _ _,p,a.ray_closed z,
    a.first_ray hz,?_,?_⟩
  · simpa only [PointMultiplet.speed,physicalUnit,inv_one,one_smul] using
      a.first_velocity hz (spaceVector x)
  simpa only [PointMultiplet.speed,physicalUnit,inv_one,one_smul] using
    a.velocity_curl hz g (spaceVector x)

#print axioms XuGap.MultipletChart.axialVector.slotB
#print axioms XuGap.MultipletChart.axialVector.velocityB
#print axioms XuGap.ScalarSource.motion

end XuGap
