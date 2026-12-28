import XuGap.AdjointWeight
import XuGap.AdjointPrimitives

/-!
# The adjoint before the transfer multiplier at both moving radii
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

variable {C} {s f b : V} {v : ℂ} {u z : WeylPair}
  {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} {w : Momentum} {R S : ℝ} {χ : CompactTransfer}
open ContinuousLinearMap
variable {c δ : ℝ}

def MultipletChart.backM (C : MultipletChart Z F) (χ : CompactTransfer)
    (x : Spatial) (f : V) (u : WeylPair) (b : V) (c δ t : ℝ) :=
  Z.shell.bandRead χ.test c δ
    (adjoint (C.logM x f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b c t))

def MultipletChart.backW (C : MultipletChart Z F) (χ : CompactTransfer)
    (x : Spatial) (f : V) (u : WeylPair) (c δ : ℝ) :=
  Z.shell.bandRead χ.test c δ (adjoint (C.lineW x f (F.rayCurrent u) c⁻¹ c))

variable (hx : x ≠ 0)
  (A : MovingSite F x u z f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)
  (L : LineFrame C x u f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)

include hx L in
theorem LineFrame.back_endpoint (p : TransferPatch χ (spinRay u) R) :
    ShellEstimate J.interior (Z.fields.vacuum : H) S (7/2) (3/2) (C.backW χ x f u) := by
  apply (MultipletChart.uniformW hx L.lab.scalar L.lab.current).reverse.far
    (W := fun t c => adjoint (C.lineW x f (F.rayCurrent u) t c)) p
  intro e
  simp only [adjointSlice,magnify,one_mul,map_smulₛₗ,Complex.conj_ofReal]

include hx A L in
theorem LineFrame.back_radial (T : CapLift Z.action) (p : TransferPatch χ (spinRay u) R) :
    RadialShell J.interior (Z.fields.vacuum : H) S (C.backM χ x f u b) := by
  have k := L.frame.even (L.lab.inner hx L.frame.lab).reverse
    (L.axes.inner (L.positions.nonzero hx) L.frame.axes).reverse (L.radial_weight hx).reverse
  obtain ⟨K,hk⟩ := k.radial_family T L.frame.lab
  apply radial_shell_estimate p (fun t ht => Classical.choice (hk t ht))
  · intro c _ _ δ _ _
    exact ((Z.shell.bandRead χ.test c δ).continuous.comp
      (adjoint.continuous.comp (A.logM_cont C hx c))).intervalIntegrable _ _
  intro c hc _ δ _ _ t ht
  rw [Z.radial_read _ _ hc ht.1,reverseScales,adjointSlice,
    C.scaledM_eq _ _ _ _ _ ht.1,map_smulₛₗ,Complex.conj_ofReal,map_smul]
  rfl

#print axioms XuGap.LineFrame.back_endpoint
#print axioms XuGap.LineFrame.back_radial

end XuGap
