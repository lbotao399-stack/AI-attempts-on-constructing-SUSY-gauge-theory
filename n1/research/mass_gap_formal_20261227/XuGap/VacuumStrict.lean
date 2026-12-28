import XuGap.VacuumTensor

/-!
# The strict vacuum estimate from physical spin covariance and the two circle families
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

include b h ht hk ha hl hs hv d d' in
theorem AxialSpin.strict_vacuum :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ i j k : Fin 4, ∀ E : ℝ, 0 < E → E ≤ 1/8 →
        ‖a.read (cartesian (F.tensor U κ l) i j k) E‖ ≤ C * E^5) ∧
      ∀ i j k : Fin 4,
        Tendsto (fun E => ‖a.read (cartesian (F.tensor U κ l) i j k) E X.fields.vacuum‖ / E^5)
          (𝓝[>] 0) (𝓝 0) := by
  let m := a.motion hv d d'
  let T := S.shellMotion X.ground
  obtain ⟨C,hc,hb,hw⟩ := m.real_bound h ht hk ha hl centerRing centerRing_zero
  have tail (i j k : Fin 4) (E : ℝ) (he : 0 < E) (hu : E ≤ 1/8) :
      Tendsto (T.innerCut (a.read (cartesian (F.tensor U κ l) i j k)) E) atTop (𝓝 0) :=
    PointMultiplet.tensor_submodule (F := F) (Z := vanishingReads T a.read E)
      (m.first.vanishing he (by linarith)) U κ l i j k
  have bound (i j k : Fin 4) (E : ℝ) (he : 0 < E) (hu : E ≤ 1/8) (s : ℝ)
      (hp : 0 < s) (hl' : s ≤ 1) := hb i j k E he hu s hp (hl'.trans hs)
  refine ⟨8/7*C,by positivity,fun i j k _ =>
    (a.bands _).bound (tail i j k) (bound i j k) hc,?_⟩
  intro i j k
  have g := (a.bands _).strict (tail i j k) (bound i j k) hc
    (fun _ he => X.interior.contract he) (fun s hp hu => hw i j k s hp (hu.trans hs))
  refine g.congr' ?_
  filter_upwards [low_energy] with E he
  rw [b.tensor he.1 (h.both ht hk ha) hl i j k]

#print axioms XuGap.AxialSpin.strict_vacuum

end XuGap
