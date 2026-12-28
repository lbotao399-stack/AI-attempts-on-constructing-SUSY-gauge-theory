import D4Bridge.WardCircles
import D4Bridge.MeasuredSplit

/-! A real stress reading suffices for the final transfer split. The
conjugate of its label need not be that very label. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {v : ℂ} {y : Momentum}

variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (C : MultipletChart Z F)
    (B : SpinKinematics Z.action) (hb : C.axialCovariance B)

variable (hv : v ≠ 0)
    (A : CapLift Z.action) (k : C.realTests)
    (c : PhysicalCircles C v)

variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))
    (w : WardLocality Z.fields)


include hb hv A k c h ht hk ha hl matchTest w in
theorem gap_of_measured_circles (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ q ∈ jointSupport J.μ, q = 0 ∨ e^2 ≤ q.1^2 - ‖q.2‖^2 := by
  obtain ⟨d,d'⟩ := c.both A k (S:=1)
  obtain ⟨r,r'⟩ := profile_pair A k
    (fun y hy he => refined_profile (fine_of_ward w) (Classical.choice (c y hy he)))
  have q := gradient_small_tensor C B hb hv d d' h ht hk ha hl i matchTest w r r'
  apply gap_of_measured_split i stress (cartesian_real_read k h ht hl matchTest) q
    (by norm_num : (0:ℝ) < 1/8) (by norm_num)
  obtain ⟨P⟩ := F.small_core U M
  have hr : ∀ y : Momentum, ‖y‖ = 1 → y 0 = 0 →
      Z.shell.RootedGradient 1 (C.wordChart P).primary v y := by
    rw [C.word_primary]
    exact d
  have hl' : ∀ y : Momentum, ‖y‖ = 1 → y 0 = 0 →
      Z.shell.reflect.RootedGradient 1 (C.wordChart P).secondary (conj v * Complex.I) y := by
    rw [C.word_secondary]
    exact d'
  choose R hn _ _ t using (C.wordChart P).root_component B (C.word_covariance P hb)
    hv hr hl' (P.dagger_law h) (P.stress_star ht) hk (P.stress_identity ha)
    hl i (C.word_test P i matchTest) P.small
  refine Z.split_of_tail i Z.shell_agrees (C := ∑ p, R p) ?_
  intro p E he hu n
  refine (t p E he hu n).trans ?_
  have g : R p ≤ ∑ j, R j :=
    Finset.single_le_sum (f := R) (fun j _ => hn j) (Finset.mem_univ _)
  gcongr

#print axioms XuGap.NativeSchwartz.gap_of_measured_circles
end XuGap.NativeSchwartz
