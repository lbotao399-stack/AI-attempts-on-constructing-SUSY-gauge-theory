import XuGap.PhysicalHigh
import XuGap.InnerRadial
import XuGap.SpinColumnPair

/-!
# Transfer error on the physical two-site chart

Each of the four terms is the corresponding field on the same
energy interval. The strict estimate uses the timelike projection.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {x : Spatial} {u z : WeylPair} {s a d b : V} {c : ℝ}
    (C : MultipletChart Z F)
    {χ : CompactTransfer} {R S : ℝ} {w : Momentum} {v : ℂ}
    {f : V} {B Y : ℝ → H →L[ℂ] H}
    (A : MovingSite F x u z f (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) b)

include A in
theorem MovingSite.errors (hx : x ≠ 0) (hu : spinRay u 0 = 1) (hz : spinRay (conj z) 0 = 1)
    (T : CapLift Z.action)
    (hs : LowComponent C false f 2) (ha : LowComponent C true (F.rayCurrent u) (5/2))
    (hm : EvenWeight Z 2 u (C.scaledM x f (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) b))
    (hB : ShellEstimate J.interior (Z.fields.vacuum : H) S 3 (1/2) (Z.shell.read χ.test B))
    (hY : HighPoints J (Z.fields.vacuum : H) Y)
    (p : TransferPatch χ (spinRay u) R) :
    ShellEstimate J.interior (Z.fields.vacuum : H) S (7/2) (1/2)
      (displacementError (fun E => Z.spinBandBar E (conj z))
        (Z.shell.read χ.test B) (C.outerM χ x f u b)
        (Z.shell.read χ.test (fun E => J.rayAct u E (Y E))) (C.outerW χ x f u)) := by
  have h₂ := (MultipletChart.radialM (S := S) A hx T hu p hm).integrate
    (fun e _ => (J.interior_band e).contraction)
  have h₃ := (hB.add h₂).variation (fun e => Z.spinBandBar e (conj z)) false
    (fun _ he _ => ⟨(Z.spin_cost he.le hz).2,(Z.spin_ground _ he).2,(Z.spin_interior _ he).2⟩)
  rw [show (3:ℝ)+1/2=7/2 by norm_num] at h₃
  have h₄ := (hY.chart_cost (Z := Z) (S := S) p).weaken
    (c := 7/2) (d := 1/2) le_rfl (by norm_num)
  have h₅ := (MultipletChart.endpointW (S := S) hx hs ha p).weaken
    (c := 7/2) (d := 1/2) le_rfl (by norm_num)
  exact (h₃.add h₄).sub h₅

#print axioms XuGap.MovingSite.errors

end XuGap
