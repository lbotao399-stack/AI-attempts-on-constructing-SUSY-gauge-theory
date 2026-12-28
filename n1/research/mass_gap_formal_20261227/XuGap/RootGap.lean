import XuGap.RootComponent
import XuGap.CoreChart

/-!
# The Ward implication from the two estimates after displacement

Only the field coordinates for the vacuum spectral representation
are restricted. Measurement, charge estimates and the final energy
projections act on the original Hilbert space.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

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

include hb hv d d' h ht hk ha hl matchTest in
theorem MultipletChart.countable_roots (hc : countableFields V) (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  choose R hn b w t using C.root_component B hb hv d d' h ht hk ha hl i matchTest hc
  have a := Z.sector_lift loc ward i hi
    (fun p => ⟨1/8,R p,by norm_num,b p⟩) w
  apply Z.gap_of_split i stress hi a (by norm_num : (0:ℝ) < 1/8) (by norm_num)
  refine Z.split_of_tail i Z.shell_agrees (C := ∑ p, R p) ?_
  intro p E he hu n
  refine (t p E he hu n).trans ?_
  have g : R p ≤ ∑ j, R j :=
    Finset.single_le_sum (f := R) (fun i _ => hn i) (Finset.mem_univ _)
  gcongr

include hb hv d d' h ht hk ha hl matchTest in
theorem MultipletChart.gap_of_roots (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  obtain ⟨P⟩ := F.small_core U M
  refine (C.wordChart P).countable_roots B (C.word_covariance P hb) hv ?_ ?_
    (P.dagger_law h) (P.stress_star ht) hk (P.stress_identity ha) hl i
    (C.word_test P i matchTest) P.small loc ward hi stress
  · rw [C.word_primary]
    exact d
  · rw [C.word_secondary]
    exact d'

#print axioms XuGap.MultipletChart.countable_roots
#print axioms XuGap.MultipletChart.gap_of_roots

end XuGap
