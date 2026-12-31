import ChargeLimit.OneFieldEscape
import ChargeLimit.OneFieldUnscaled
import ChargeLimit.OneFieldConstruction

/-! In a vacuum sector a nonzero connected bilinear two-point number prevents collapse of the response coefficient. All spectral information and the common exact triple follow from the approximate tests. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

lemma local_of_zero (W : SectorBase T) (h : Single W)
    (hz : ∀ c : Clause B, read (vacuumNumber (kinBase W)) z y w c = 0) :
    LocalEquations T z y w :=
  h.equations (B:=B) fun i => Complex.ofReal_eq_zero.mp (hz (some (.inl i)))

theorem Approx.spectral (hl : LocalMoments m) (h : Approx B m) : SpectralMoments m := by
  have hu := h.energy hl
  obtain ⟨z,y,w,he⟩ := (unbounded_iff hl B).mp h
  obtain ⟨T,W,D,hm⟩ := model hl
  refine ⟨hl.fields,hl.invariant,?_⟩
  rw [← hm] at hu he ⊢
  have le := local_of_zero W (hu.single W) he
  have ht := (clock_zero (w:=w) (z:=z) (y:=y) (m:=vacuumNumber (kinBase W))).mp (he none)
  exact Realization.energy W ((cone D ht le).on_words W D)

theorem nonzero (hl : LocalMoments m) (he : Ergodic (entry m))
    (hc : ∃ f g, connected m f g ≠ 0) (h : ∀ c : Clause B, read m z y w c = 0) : w ≠ 0 := by
  have ha := approx_of_zero h
  have hm : MomentAxioms m := ⟨ha.spectral hl,he⟩
  have hu := ha.energy hl
  obtain ⟨T,W,hw⟩ := (wightman_moments_iff m).mp hm
  rw [← hw] at hu hc h
  exact automatic B W hc (local_of_zero (base W) (hu.single (base W)) h)

theorem approximate_iff (B : TestFamily) (hl : LocalMoments m) (he : Ergodic (entry m))
    (hc : ∃ f g, connected m f g ≠ 0) :
    Approx B (Screen.clip m) ↔ ∃ z y w, Ward.Tests m z y w := by
  constructor
  · intro h
    obtain ⟨z,y,w,hz⟩ := (unbounded_iff hl B).mp (h.congr (Screen.clip_eq m))
    exact ⟨z,y,w,(algebra_iff hl B).mp (all_iff.mp ⟨nonzero hl he hc hz,hz⟩)⟩
  rintro ⟨z,y,w,h⟩
  exact ((finite_iff hl B).mpr h).approx

end ChargeLimit.OneField
