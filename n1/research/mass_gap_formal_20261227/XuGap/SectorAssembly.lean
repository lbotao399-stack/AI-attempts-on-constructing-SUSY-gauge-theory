import XuGap.StrictSector
import XuGap.PhysicalShell

/-!
# The spectral gap from the tensor motion on one continuum sector

The shell action has to agree with physical translations on the band.
The proof obtains its spectral support, the high-transfer estimate,
both limits of the charged point commutator and the Ward conclusion.
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι) {F : PointMultiplet Z.fields.susy V τ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum} [SigmaFinite μ] {L : Momentum → V →ₗ[ℂ] Y}
    {R : Type} [Group R] [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableInv R]
    {a : SpectralOrbit R μ (axialWeight (fun k => F.axialForm (L k)))}
    {P : ℝ → H →L[ℂ] H}
    {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H} {T : ShellTranslations P (Z.fields.vacuum : H)}
    {U : SpinStress V} {κ : ℝ} {l : ℂ}
    {A A' : CompressedSpinor H} {v : ℂ} {S : ℝ}
    {O W : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : V →ₛₗ[starRingEnd ℂ] V}
    (m : TensorMotion O W F Z.energy Z.fields.vacuum T X A A' S v)
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (hs : 1 ≤ S)
    (b : SpinCover a) (η : Measure R) [SFinite η] [η.IsMulLeftInvariant] [NeZero η]
    (c : VacuumResolution F m.joint Z.fields.vacuum X μ L)
    (d : ∀ E, 0 < E → E ≤ 1/8 → Nonempty (BandActions F Z.energy X E))

    (i : TripleIndex → ι)
    (matchTensor : ∀ p, X (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2) =
      originOp (Z.fields.form (i p)))

    (agree : T.agrees J)

include m h ht hk ha hl hs matchTensor agree in
theorem ContinuumSector.tensor_split :
    Z.transferSplit i (1/8) := by
  obtain ⟨C,hc,hb,_⟩ := m.real_bound h ht hk ha hl centerRing centerRing_zero
  have low (p : TripleIndex) (e : ℝ) (he : 0 < e) (hu : e ≤ 1/8) :
      Tendsto (T.innerCut (Z.tensorFamily i p) e) atTop (𝓝 0) := by
    rw [ContinuumSector.tensorFamily,← matchTensor p]
    exact PointMultiplet.tensor_submodule (F := F) (Z := vanishingReads T X e)
      (m.first.vanishing he (by linarith)) U κ l p.1 p.2.1 p.2.2
  have bound (p : TripleIndex) (e : ℝ) (he : 0 < e) (hu : e ≤ 1/8) (s : ℝ)
      (hp : 0 < s) (hu' : s ≤ 1) :
      ‖T.read centerRing.test (Z.tensorFamily i p) e s‖ ≤ C * e^5 * s^((3:ℝ)/2) := by
    rw [ContinuumSector.tensorFamily,← matchTensor p]
    exact hb p.1 p.2.1 p.2.2 e he hu s hp (hu'.trans hs)
  refine Z.split_of_tail i agree (C := 8/7*C) ?_
  intro p e he hu n
  rw [mul_assoc (8/7) C (e^5)]
  exact (Z.physical_outer i agree p).tail (low p) (bound p) hc he hu n

include h ht hk ha hl hs b η c d matchTensor agree in
theorem ContinuumSector.assembled_gap (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  have u (a b c : Fin 4) : OuterBands T (X (cartesian (F.tensor U κ l) a b c)) := by
    rw [matchTensor (a,b,c)]
    exact Z.physical_outer i agree _
  have small := Z.strict_tensor m h ht hk ha hl hs b η c d u i matchTensor loc ward hi
  have split := Z.tensor_split m h ht hk ha hl hs i matchTensor agree
  exact Z.gap_of_split i stress hi small (by norm_num : (0:ℝ) < 1/8) (by norm_num) split

#print axioms XuGap.ContinuumSector.tensor_split
#print axioms XuGap.ContinuumSector.assembled_gap

end XuGap
