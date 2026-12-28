import D4Bridge.WardLaboratory
import XuGap.TensorCollisionRay

/-! Return to the unprojected collision tensors. Both columns and both
spectral conclusions use the original chart and compact Ward action. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

variable {Ω E₀ E₁ I : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    {D : AngularExpansion Ω E₀ E₁} {P : Separated I V} {S : DottedSpin V WeylPair}
    {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart}
    {s one : V} {v : ℂ} {w : Momentum} {x : Spatial}
    {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (p : A.tensorFields) (hs : A.statistics) (ho : A.oddStatistics) (d : B.chargeLaw)
    (T : CapLift Z.action) (k : C.realTests) (hv : v ≠ 0)
    {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ j, C.represents (i j) (cartesian (F.tensor U κ l) j.1 j.2.1 j.2.2))

include hs ho d T k hv h ht hk ha hl matchTest in
theorem gap_of_ward_tensors
    (unit : ScalarIdentity F one) (hn : C.normalizedUnit one)
    (scalar : PointScalar F s) (scalarSpin : ∀ g, A.act g s = s)
    (hz : C.point s Z.fields.vacuum Z.fields.vacuum = v)
    (lines : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      ∃ (D : AngularExpansion Ω E₀ E₁) (S : DottedSpin V WeylPair) (P : Separated I V)
        (K : UnitGradient D S P (H →L[ℂ] H)) (L : FinitePart) (n : ℕ)
        (a : CommonCollision A K L one v),
        (let x := (1/2:ℝ) • spatialPart w
         ∀ j, WilsonAlong J n (K.ray (spinUnit j))
           (C.logN x s (F.oneForm (spaceVector x) (spinUnit j)))) ∧ a.rays p w s)
    (ward : WardLocality Z.fields) (hi : ∀ j, Z.fields.conjugate (i j) = i j)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ q ∈ jointSupport J.μ, q = 0 ∨ e^2 ≤ q.1^2 - ‖q.2‖^2 := by
  refine gap_of_ward_laboratory C (Ω := Ω) (A := E₀) (B := E₁) (I := I) B A.vector T k hv
    h ht hk ha hl i matchTest unit hn scalar.even ?_ ward hi stress
  intro w hw he
  obtain ⟨D,S,P,K,L,n,a,col,ray⟩ := lines w hw he
  have e : C.HasParity false s := hs s (scalarSpin B.central)
  exact ⟨D,S,P,K,L,n,A.laboratory d T scalar unit hn e hz scalarSpin he col
    (CommonCollision.laboratory ray unit hs ho d)⟩

#print axioms XuGap.NativeSchwartz.gap_of_ward_tensors
end XuGap.NativeSchwartz
