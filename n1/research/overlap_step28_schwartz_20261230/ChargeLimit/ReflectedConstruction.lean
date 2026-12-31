import ChargeLimit.SchemeChecks

/-! Assembly with normalized and reflected scalar data. For the
construction implications the normalization test is redundant. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Reconstruction
open Physical Ordered GNS Coordinates Reflection Tubes
variable (B : TestFamily) (P : ∀ k, Patch k)
    {L : Regulators} {z y w : ℂ} {g : Test} {b : ℝ}

theorem scheme_bounded_iff (hn : shrink L = L) :
    SchemeChecks P L ∧ VacuumBounds (decoded P L) ↔ BoundedLimit L := by
  constructor
  · rintro ⟨h,hv⟩
    obtain ⟨hc,hr⟩ := sampled_regular h.sampled
    rw [h.sampled.decoded_eq] at hv
    exact ⟨hc,hr,h.spectral hn,hv⟩
  intro h
  obtain ⟨hc,hs,hv⟩ := (sampled_bounded P).mpr h
  exact ⟨(scheme_checks_iff hn).mpr ⟨hc,hs.fields,hs.invariant⟩,hv⟩

theorem scheme_charged_iff (hn : shrink L = L) :
    SchemeChecks P L ∧ VacuumBounds (decoded P L) ∧ Ward.Counted B (decoded P L) z y w ↔
      ChargedLaw L z y w (fun _ => True) := by
  rw [scheme_checks_iff hn,← charged_law_iff B P,Charges,and_assoc]

variable {P}

theorem Sampled.reflected_suffices (h : Sampled P L) (hn : shrink L = L)
    (hp : AsymptoticReflection L) (hr : RowChecks (decoded P L)) (hv : VacuumBounds (decoded P L))
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (hb : b < 8) (he : EuclideanEstimates L.table g b)
    (hw : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  have hc := (sampled_regular h).1
  have hs : SchemeChecks P L := ⟨h,he.normalized hc hg,hp,hr⟩
  exact ((scheme_bounded_iff P hn).mp ⟨hs,hv⟩).euclidean B hg hi hb he hw

theorem Sampled.from_comparison (h : Sampled P L) (hn : shrink L = L)
    (hp : AsymptoticReflection L) (hr : RowChecks (decoded P L)) (hv : VacuumBounds (decoded P L))
    (hs : Free.LatticeShort L) (hw : Passes B (measurements B L.table)) :
    Paper.SuperYangMills := by
  obtain ⟨g,hg,hi,he⟩ := hs.estimates (sampled_regular h).1
  exact h.reflected_suffices B hn hp hr hv hg hi (by norm_num) he hw

end ChargeLimit.Reconstruction
