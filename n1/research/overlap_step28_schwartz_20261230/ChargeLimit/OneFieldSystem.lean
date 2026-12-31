import ChargeLimit.OneFieldFourth
import ChargeLimit.OneFieldShort

/-! A countable family of finite word equalities. Neither a spectral axiom nor any equation on a nonempty ket is required. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

def Vacuum (B : TestFamily) (m : Word → ℂ) (z y w : ℂ) :=
  w ≠ 0 ∧ Ward.vacuumTest m z y = 0 ∧ ∀ i, Ward.error B m z y w i [] = 0

def Algebra (B : TestFamily) (m : Word → ℂ) (z y w : ℂ) :=
  Balance B m z y ∧ Vacuum B m z y w

lemma vacuum_of_tests (B : TestFamily) (h : Ward.Tests m z y w) : Vacuum B m z y w :=
  ⟨h.nonzero,h.vacuum,fun i => (h.counted B).equations i []⟩

theorem energy_iff (hl : LocalMoments m) (B : TestFamily) :
    Inequalities B m ∧ Vacuum B m z y w ↔ Ward.Tests m z y w := by
  constructor
  · rintro ⟨ha,hw,ht,hv⟩
    exact (prior_iff hl B).mp ⟨ha.samples hl,hw,ht,hv⟩
  intro h
  exact ⟨(balance_of_tests B hl h).energy hl,vacuum_of_tests B h⟩

theorem algebra_iff (hl : LocalMoments m) (B : TestFamily) :
    Algebra B m z y w ↔ Ward.Tests m z y w :=
  ⟨fun h => (energy_iff hl B).mp ⟨h.1.energy hl,h.2⟩,
    fun h => ⟨balance_of_tests B hl h,vacuum_of_tests B h⟩⟩

theorem Algebra.spectral (hl : LocalMoments m) (h : Algebra B m z y w) :
    SpectralMoments m :=
  ((algebra_iff hl B).mp h).spectral hl

lemma Algebra.congr {t : Word → ℂ} (he : Screen.Coincide m t) (h : Algebra B m z y w) :
    Algebra B t z y w := by
  have h₂ : Match m t := fun b hb => he b (.inl hb)
  have h₄ : ∀ b : Word, b.length = 4 → m b = t b := fun b hb => he b (.inr (.inr (.inl hb)))
  refine ⟨(balance_congr h₂ h₄).mp h.1,h.2.1,
    (Screen.same_clock he z y).symm.trans h.2.2.1,fun i => ?_⟩
  exact (Screen.same_error he z y w i.1 i.2.1 i.2.2).symm.trans (h.2.2.2 i)

theorem finite_iff (hl : LocalMoments m) (B : TestFamily) :
    Algebra B (Screen.clip m) z y w ↔ Ward.Tests m z y w := by
  rw [← algebra_iff hl B]
  exact ⟨fun h => h.congr (Screen.clip_eq m),
    fun h => h.congr (fun b hb => (Screen.clip_eq m b hb).symm)⟩

end ChargeLimit.OneField
