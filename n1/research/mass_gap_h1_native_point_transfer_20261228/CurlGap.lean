import D4Bridge.FifthCurl

/-! The sharp annular input concerns the odd curl fields only. The
transfer cutoff for the stress tensor follows from the root estimate. -/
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
    [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (C : MultipletChart Z F)
    (B : SpinKinematics Z.action) (hb : C.axialCovariance B)

variable {v : ℂ} (hv : v ≠ 0)
    (d : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      Z.shell.RootedGradient 1 C.primary v w)
    (d' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      Z.shell.reflect.RootedGradient 1 C.secondary (conj v * Complex.I) w)


variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))
    (w : WardLocality Z.fields)
    (sharp : ∀ z : WeylPair, curlSharp C (F.rightHook.currentCurl z) ∧
      curlSharp C (F.leftHook.currentCurl z))

include hb hv d d' h ht hk ha hl matchTest w sharp in
theorem sharp_small_tensor : Z.smallTensor i := by
  intro δ hδ
  have H' (p : TripleIndex) :
      ∀ᶠ E in 𝓝[>] (0:ℝ), ‖Z.tensorFamily i p E‖ ≤ δ*E^5 := by
    have h₁ := sharp_tensor C B hb hv d d' h ht hk ha hl w sharp p.1 p.2.1 p.2.2
    filter_upwards [low_energy,h₁.eventually (gt_mem_nhds hδ)] with E he hE
    have h₂ : Z.tensorFamily i p = C.full (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2) :=
      (C.read_origin (matchTest p)).symm
    rw [h₂]
    exact (div_le_iff₀ (pow_pos he.1 5)).mp (le_of_lt hE)
  filter_upwards [eventually_all.mpr H'] with E he
  exact Finset.sup'_le _ _ (fun p _ => he p)

include hb hv d d' h ht hk ha hl matchTest w sharp in
theorem gap_of_curl_profiles (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  have q := sharp_small_tensor C B hb hv d d' h ht hk ha hl i matchTest w sharp
  apply Z.gap_of_split i stress hi q (by norm_num : (0:ℝ) < 1/8) (by norm_num)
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

#print axioms XuGap.NativeSchwartz.sharp_small_tensor
#print axioms XuGap.NativeSchwartz.gap_of_curl_profiles
end XuGap.NativeSchwartz
