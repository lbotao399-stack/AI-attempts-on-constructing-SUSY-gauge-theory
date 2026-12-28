import XuGap.VacuumCoordinate
import XuGap.SectorAssembly

/-!
# From spin covariance and the two circle families to the invariant mass bound
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} {a : MultipletLabels X F}
    {E : ℝ}

variable [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L]
    (b : AxialSpin a)
variable [LocallyCompactSpace L] [SecondCountableTopology L]
    {U : SpinStress V} {κ : ℝ} {l : ℂ}
variable {O W : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {v : ℂ} {R : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (hs : 1 ≤ R) (hv : v ≠ 0)
    (d : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      CircleData O W (S.shellMotion X.ground) R a.rightCurrent v w)
    (d' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      CircleData O W (S.shellMotion X.ground).reflect R a.leftCurrent (conj v) w)

variable (i : TripleIndex → ι)
    (idD : ∀ p, a.Identifies (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))

omit [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L]
  [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem ContinuumSector.motion_agrees (X : ContinuumSector S L ι) :
    (S.shellMotion X.ground).agrees S := by
  intro e he _ A hA x
  change S.fullShift e x A = _
  rw [S.fullShift_apply he.le,hA]

include b h ht hk ha hl hs hv d d' idD in
theorem AxialSpin.small (loc : OperatorLocality X.fields) (ward : WardLocality X.fields)
    (hi : ∀ p, X.fields.conjugate (i p) = i p) :
    X.smallTensor i := by
  obtain ⟨C,_,hb,hw⟩ := b.strict_vacuum h ht hk ha hl hs hv d d'
  refine X.sector_lift loc ward i hi ?_ ?_
  · intro p
    rw [← a.coordinate (idD p)]
    exact ⟨1/8,C,by norm_num,hb p.1 p.2.1 p.2.2⟩
  intro p
  rw [← a.coordinate (idD p)]
  exact hw p.1 p.2.1 p.2.2

include b h ht hk ha hl hs hv d d' idD in
theorem AxialSpin.gap_of_circles (loc : OperatorLocality X.fields) (ward : WardLocality X.fields)
    (hi : ∀ p, X.fields.conjugate (i p) = i p) (stress : StressSystem X.fields i) :
    ∃ e : ℝ, 0 < e ∧ S.HP e = 0 ∧
      LinearMap.range (S.cut e).toLinearMap =
        Submodule.span ℂ ({(X.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  have small := b.small h ht hk ha hl hs hv d d' i idD loc ward hi
  have split := X.tensor_split (a.motion hv d d') h ht hk ha hl hs i
    (fun p => a.coordinate (idD p)) X.motion_agrees
  exact X.gap_of_split i stress hi small (by norm_num : (0:ℝ) < 1/8) (by norm_num) split

#print axioms XuGap.ContinuumSector.motion_agrees
#print axioms XuGap.AxialSpin.small
#print axioms XuGap.AxialSpin.gap_of_circles

end XuGap
