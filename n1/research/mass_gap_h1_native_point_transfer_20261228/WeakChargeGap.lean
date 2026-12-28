import D4Bridge.OrdinaryGap
import D4Bridge.FixedNormalization

/-! Use the original stress action on pairs of word states for one
fixed compact time profile. The test radii can depend on the pair. -/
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
    {κ : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (hk : κ ≠ 0)

include hs ho d T k hv h hk in
theorem gap_of_weak_normalization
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
    (ward : WardLocality Z.fields) (charge : weakNormalization C κ) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ q ∈ jointSupport J.μ, q = 0 ∨ e^2 ≤ q.1^2 - ‖q.2‖^2 := by
  exact gap_of_ordinary_tensors A p hs ho d T k hv h hk unit hn scalar scalarSpin hz lines
    ward (weak_ordinary C (test_parity A p hs ho) κ charge)

include hs ho d T k hv h hk in
theorem gap_of_weak_chart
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
    (gen : coversTests C) (charge : weakNormalization C κ) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ q ∈ jointSupport J.μ, q = 0 ∨ e^2 ≤ q.1^2 - ‖q.2‖^2 := by
  exact gap_of_weak_normalization A p hs ho d T k hv h hk unit hn scalar scalarSpin hz lines
    (ward_of_tests gen (test_parity A p hs ho)) charge

#print axioms XuGap.NativeSchwartz.gap_of_weak_normalization
#print axioms XuGap.NativeSchwartz.gap_of_weak_chart
end XuGap.NativeSchwartz
