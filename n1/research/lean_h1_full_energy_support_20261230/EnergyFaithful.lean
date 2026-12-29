import EnergyUpper
import EnergyWindow

/-!
# A missing set of positive length forces a flat low-energy band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]

theorem no_hole (A : LorentzAction S L) {s : Set ℝ} (hs : MeasurableSet s)
    (z : ∀ x : H, S.μ x (Prod.fst ⁻¹' s) = 0) {d : ℝ} (hd : 0 ≤ d)
    (active : S.cut d ≠ S.cut 0) : volume (s ∩ Ioi d) = 0 := by
  by_contra hz
  apply active
  rw [flat_iff S hd]
  intro x
  have v : ∀ᵐ p ∂S.μ x, p ∉ Prod.fst ⁻¹' Ioc 0 d := by
    filter_upwards [upper_null A hs z x] with p hp
    intro h
    exact hz (measure_mono_null (show s ∩ Ioi d ⊆ s ∩ Ioi p.1 from
      fun _ hy => ⟨hy.1,lt_of_le_of_lt h.2 hy.2⟩) (hp h.1))
  rw [ae_iff] at v
  simpa only [not_not] using v

theorem faithful_above (A : LorentzAction S L) {s : Set ℝ} (hs : MeasurableSet s)
    (z : ∀ x : H, S.μ x (Prod.fst ⁻¹' s) = 0) {e : ℝ} (he : 0 < e)
    (active : ∀ d, e < d → S.cut d ≠ S.cut 0) :
    volume (s ∩ Ioi e) = 0 := by
  let U (r : {q : ℚ // e < (q:ℝ)}) := s ∩ Ioi (r.val:ℝ)
  have c : s ∩ Ioi e ⊆ ⋃ r, U r := by
    rintro y ⟨ys,ey⟩
    obtain ⟨q,hq,lq⟩ := exists_rat_btwn (show e < y from ey)
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,ys,lq⟩
  refine measure_mono_null c (measure_iUnion_null fun r => ?_)
  exact no_hole A hs z (he.trans r.property).le (active _ r.property)

#print axioms GoT.Energy.no_hole
#print axioms GoT.Energy.faithful_above
end GoT.Energy
