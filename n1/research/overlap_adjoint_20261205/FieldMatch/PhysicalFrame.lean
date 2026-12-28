import MeanSymmetry
import ReferenceFrame
import LocalBounds.SiteFrame

/-!
# Deriving the collision inputs in every physical dotted frame

The same Euclidean pair, complementary charge, physical one-form and
graded band tests supply the two sides of the descent. Rotation of
the centered part is read in the neutral representation. The spin
and boost laws on the Wilson sums are tested before the finite part.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ one : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {S : DottedSpin Y Z}
    {G E D W I K : Type} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [AddCommGroup W] [Module ℂ W] {P : Separated I E} {Q : Separated K D}
    {M : MovingProbes P (atTop : Filter ℝ)} {N : MovingProbes Q (atTop : Filter ℝ)}
    {R : NeutralRing G E D W} {m₀ : E →ₗ[ℂ] ℂ} {ξ ξP : ℂ}
    {B : PeriodicComparison R M N m₀ ξ ξP}


variable [MeasurableMul₂ G] [MeasurableInv G] [NormedSpace ℝ E] [NormedSpace ℝ D]


    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {Ψ : PointFamily m Λ} (q : Charges g Ψ.grade)
    {T W₀ J₁ : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup W₀] [Module ℂ W₀]
    {R₀ : RotationFields Y} {test : RotationTests T} {map : T →ₗ[ℂ] Y →ₗ[ℂ] W₀}
    {z : Z} {d : DottedFrame S z R₀.q} {boost : PointBoost R₀.q}
    {shell : RotationShell R₀ test map J₁}
    {A : PairFields C φ one S B}

structure PhysicalFrame (A : PairFields C φ one S B)
    (d : DottedFrame S z R₀.q) (boost : PointBoost R₀.q)
    (shell : RotationShell R₀ test map J₁) where
  charges : FrameCharges F A.embed R₀ (components z) (components (perp z))
  rotation : ∃ r, ∀ x, d.act (A.i x) = A.i (R.act r x)
  U : ∀ i, DescendantWord C φ A.embed (components z) i
  t : Fin 2 → ℂ
  nonzero : ∀ i, t i ≠ 0
  spin : ∀ i, tested_weight A.tests shell.rotation (t i)
    (((U i).word A.separates).localSum ())
  scalar : ∀ v, shell.rotation (d.Y v) = 0
  vector : ∀ i v, shell.rotation (R₀.p i v) =
    t i • R₀.p i v + R₀.p i (shell.rotation v)
  weight : ∀ r, tested_weight A.tests (boost.act r) (Real.exp (r*(3/2)) : ℂ)
    (local_component (fun i => (U i).word A.separates) (components (bar z)))
  parity : ∀ v, SingleParity F true (A.embed v) → boost.parity v = -v
  source_weight : ∀ v, boost.Weight (1/2) (d.Y v)
  source_odd : ∀ v, SingleParity F true (A.embed (d.Y v))
  derivative : ∀ r v, boost.act r (R₀.along (components (bar z)) v) =
    (Real.exp r : ℂ) • R₀.along (components (bar z)) (boost.act r v)
  even_p : ∀ v, boost.parity (R₀.along (components (bar z)) v) =
    R₀.along (components (bar z)) (boost.parity v)

variable (a : PhysicalFrame A d boost shell)
    (same : q.physical = Z₀.fields.susy) (h : PointScalar F φ)
    (k : ScalarIdentity F one) (hn : C.normalizedUnit one) (fp : FinitePart)

include same h in
omit [NormedSpace ℝ D] [FiniteDimensional ℂ D] in
theorem PhysicalFrame.tested_descent (a : PhysicalFrame A d boost shell)
    (hz : det z (perp z) = 1) (i : Fin 2) (j : BandTest H) :
    ((a.U i).word A.separates).test () (j.charge Z₀ (components (perp z))) =ᶠ[atTop]
      pair_test C φ (j.derivative J (components z) i) := by
  filter_upwards [((a.U i).estimates j.nonneg).1,(A.estimates h j.nonneg).1] with t ht hs
  have e : components z 0 * components (perp z) 1 -
      components z 1 * components (perp z) 0 = 1 := by simpa [components,det] using hz
  exact congrArg (j.probe false) (mean_descent (P := Ψ) C q same h e i t j.nonneg ht hs)

def PhysicalFrame.derive (a : PhysicalFrame A d boost shell)
    (same : q.physical = Z₀.fields.susy) (h : PointScalar F φ)
    (k : ScalarIdentity F one) (hn : C.normalizedUnit one) (fp : FinitePart)
    (hz : det z (perp z) = 1) :
    FrameData ((A.data h k hn).reference fp) d (components (bar z)) boost shell where
  U i := (a.U i).word A.separates
  invariant := by
    obtain ⟨r,hr⟩ := a.rotation
    apply (A.data h k hn).turn
    intro x hx
    exact (hr x).trans (congrArg A.i (hx r))
  Q := BandTest.charge Z₀ (components (perp z))
  L := BandTest.derivative J (components z)
  move_q := a.charges.move_q C
  move_p := a.charges.move_p C
  descent := PhysicalFrame.tested_descent (Ψ := Ψ) q same h a hz
  constant := a.charges.constant A.separates A.unit k
  t := a.t
  nonzero := a.nonzero
  spin_U i := part_weight fp _ _ _ (a.spin i)
  spin_Y i := by rw [a.vector,a.scalar,map_zero,add_zero]
  weight_U r := component_weight fp _ _ _ _ (a.weight r)
  odd_U := component_odd fp _ _ _ (fun i j => a.parity _ ((a.U i).odd j))
  weight_Y := a.source_weight _
  odd_Y := a.parity _ (a.source_odd _)
  derivative := a.derivative
  even_p := a.even_p

#print axioms XuGap.EnergyUnits.PhysicalFrame.tested_descent
end EnergyUnits
end XuGap
