import ChargeLimit.OneFieldInduction
import ChargeLimit.OneFieldSamples
import ChargeLimit.WardCounted

/-! Start with local moments only. The single-letter quadratures suffice to promote every empty-ket equation, after which the full spectral condition follows from the mixed algebra. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

structure Prior (B : TestFamily) (m : Word → ℂ) (z y w : ℂ) : Prop where
  single : Samples B m
  nonzero : w ≠ 0
  clock : Ward.vacuumTest m z y = 0
  vacuum : ∀ i, Ward.error B m z y w i [] = 0

lemma Single.error (h : Single W) (i : B.Insertion)
    (he : Ward.error B (vacuumNumber (kinBase W)) z y w i [] = 0) (b : B.Code) :
    Ward.error B (vacuumNumber (kinBase W)) z y w i b = 0 := by
  have hz := (Ward.square_zero (z:=z) (y:=y) (w:=w) W i.1 i.2.1 i.2.2 []).mp he
  obtain ⟨r,hr⟩ := (Moment.operator_form i.1
    (Physical.supported.compact (B.inside i.1 i.2.1.property)) z y w 1 i.2.2).located T
  exact (Ward.square_zero W i.1 i.2.1 i.2.2 (B.decode b)).mpr (h.words hr hz _ (B.compact b))

lemma Prior.counted (hl : LocalMoments m) (h : Prior B m z y w) : Ward.Counted B m z y w := by
  obtain ⟨T,W,_,he⟩ := hl.cyclic
  rw [← he] at h ⊢
  have hs : Single W := fun d f _ => h.single.forward W d f
  exact ⟨h.nonzero,h.clock,fun i => hs.error i (h.vacuum i)⟩

theorem prior_iff (hl : LocalMoments m) (B : TestFamily) :
    Prior B m z y w ↔ Ward.Tests m z y w := by
  constructor
  · exact fun h => (Ward.counted_iff B hl).mp (h.counted hl)
  intro h
  obtain ⟨T,W,_,he⟩ := hl.cyclic
  rw [← he] at h ⊢
  exact ⟨samples_of_spectrum B W (h.spectrum W),h.nonzero,h.vacuum,
    fun i => (h.counted B).equations i []⟩

theorem Prior.spectral (hl : LocalMoments m) (h : Prior B m z y w) : SpectralMoments m :=
  ((prior_iff hl B).mp h).spectral hl

end ChargeLimit.OneField
