import ExactContacts.BoxMargin
import ExactContacts.SeparatedCover

/-!
# Test-free characterizations of the lower and upper bounds

Mass cannot escape every compact set of separated pairs if the
signal is present. The converse uses compactness of one region,
with no condition on which sites dominate as the cutoff varies.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi MagneticVacuum
namespace ExactContacts.Marked

variable {P : Programme} {X : Auxiliary P}

def CompactMargin (X : Auxiliary P) : Prop :=
  ∃ K : Set (E4 × E4), IsCompact K ∧ K ⊆ interiorPairs X.d ∧ ∃ b : ℝ, 0 < b ∧
    Rectangles fun i N => b ≤ localMass X i N K

theorem compact_of_boxes (s : BoxMargin X) : CompactMargin X := by
  obtain ⟨K,L,h,e⟩ := s
  exact ⟨K ×ˢ L,h.first.prod h.second,h.inside,e⟩

variable (a : ∀ᶠ i in atTop, Matched X i)
include a

theorem signal_of_compact (s : CompactMargin X) : Signal X := by
  obtain ⟨K,c,t,b,hb,r⟩ := s
  obtain ⟨F,z⟩ := compact_family c t
  obtain ⟨p,m,hp,hm,l⟩ := (rectangles_iff _).mp r
  refine ⟨p,m,hp,hm,?_⟩
  intro q e hq he small
  let δ := b/(2*(F.card+1:ℝ))
  have dp : 0 < δ := by unfold δ; positivity
  have d : (F.card:ℝ) * (2*δ) < b := by
    have w : 2*((F.card:ℝ)+1)*δ = b := mul_div_cancel₀ _ (by positivity)
    linarith only [w,dp]
  have k := (eventually_all_finset F).mpr fun t _ =>
    small _ _ t.property.sep δ dp
  obtain ⟨i,lo,hi,h⟩ := (k.and ((hq.tendsto_atTop.eventually l).and
    ((hp.comp hq).tendsto_atTop.eventually a))).exists
  obtain ⟨N,w,u⟩ := (((eventually_all_finset F).mpr lo).and
    (he.tendsto_atTop.eventually hi)).exists
  refine (not_le.mpr d) ((u.trans (z _ h _)).trans ?_)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (w j hj).le zero_le_two

theorem compact_equivalence : Signal X ↔ CompactMargin X :=
  ⟨fun s => compact_of_boxes (lower_region a s),signal_of_compact a⟩

theorem bounded_equivalence :
    (∀ f g : Test, SepP X.d [f,g] →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.pair i N f g‖ ≤ C) ↔
    (∀ K : Set (E4 × E4), IsCompact K → K ⊆ interiorPairs X.d →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, localMass X i N K ≤ C) := by
  constructor
  · intro h K c t
    obtain ⟨F,z⟩ := compact_family c t
    choose C u using fun j : Plateaux X.d => h _ _ j.property.sep
    refine ⟨∑ j ∈ F, 2 * C j,?_⟩
    filter_upwards [a,(eventually_all_finset F).mpr (fun j _ => u j)] with i m v
    filter_upwards [(eventually_all_finset F).mpr v] with N w
    exact (z _ m _).trans (Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (w j hj) zero_le_two)
  intro h f g s
  have w := separated_of_tests s
  obtain ⟨C,u⟩ := h _ (w.first.prod w.second) w.inside
  refine ⟨SchwartzMap.seminorm ℂ 0 0 f * SchwartzMap.seminorm ℂ 0 0 g * C,?_⟩
  filter_upwards [a,u] with i m v
  exact v.mono fun N z => (measure_norm N m s).trans
    (mul_le_mul_of_nonneg_left z (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))

end ExactContacts.Marked
