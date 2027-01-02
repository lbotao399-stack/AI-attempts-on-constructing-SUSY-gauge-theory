import ExactContacts.Pair
import MagneticVacuum.Witness

/-! # A single separated witness without periodic compactness -/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi MagneticVacuum
namespace ExactContacts.Marked

variable {P : Programme} (X : Auxiliary P)

theorem signal_iff_witness : Signal X ↔ MagneticVacuum.Witness X := by
  refine ⟨fun s => ?_,signal_of_witness⟩
  obtain ⟨j,b,hb,r⟩ := (signal_iff_probe X).mp s
  obtain ⟨p,c,hp,hc,w⟩ := (rectangles_iff _).mp r
  refine ⟨_,_,(probes j).sep,b,hb,(rectangles_iff _).mpr ⟨p,c,hp,hc,?_⟩⟩
  filter_upwards [w,hp.tendsto_atTop.eventually (eventually_matched X)] with i e h
  exact e.mono fun N m => (numerator_norm X _ _ (left j,right j) _).mpr
    ((pair_lower_iff _ h (probes j) _).mpr m)

theorem witness_iff_tail : MagneticVacuum.Witness X ↔ TailMargin X :=
  (signal_iff_witness X).symm.trans (signal_iff_tail X)

theorem fixed_pair_iff {i : ℕ} (h : 2*X.d ≤ P.tr.side i) (N : ℕ)
    {f g : Test} (s : Profiles X.d f g) :
    0 < (X.pair i N f g).re ↔ (event X i N f g).Nonempty :=
  pair_pos_iff N (aligned_pair X h) s

end ExactContacts.Marked
