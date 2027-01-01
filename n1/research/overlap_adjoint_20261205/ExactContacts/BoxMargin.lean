import ExactContacts.OnePair
import ExactContacts.LocalMass

/-!
# The signal is equivalent to mass in one separated compact product

The two lower bounds use the same double subsequence. No
convergence, growth, positivity of a finite transfer matrix or
regularity of any limit distribution is assumed.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi MagneticVacuum
namespace ExactContacts.Marked

variable {P : Programme} {X : Auxiliary P}

def BoxMargin (X : Auxiliary P) : Prop :=
  ∃ K L : Set E4, Separated X.d K L ∧ ∃ b : ℝ, 0 < b ∧
    Rectangles fun i N => b ≤ localMass X i N (K ×ˢ L)

variable (a : ∀ᶠ i in atTop, Matched X i)

include a

theorem lower_region (s : Signal X) : BoxMargin X := by
  obtain ⟨p,c,hp,hc,d⟩ := s
  obtain ⟨j,q,e,hq,he,b,hb,h⟩ := positive_probe a hp d
  let f := left j
  let g := right j
  let A := SchwartzMap.seminorm ℂ 0 0 f + 1
  let B := SchwartzMap.seminorm ℂ 0 0 g + 1
  have u : 0 < A := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  have v : 0 < B := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  have t := (probes j).sep
  refine ⟨_,_,separated_of_tests t,b/(A*B),div_pos hb (mul_pos u v),(rectangles_iff _).mpr
    ⟨p ∘ q,c ∘ e,hp.comp hq,hc.comp he,?_⟩⟩
  filter_upwards [h,(hp.comp hq).tendsto_atTop.eventually a] with i l m
  refine l.mono fun N z => (div_le_iff₀' (mul_pos u v)).mpr (z.trans ?_)
  exact measure_upper _ m t u.le
    (fun x => (SchwartzMap.norm_le_seminorm ℂ f x).trans (le_add_of_nonneg_right zero_le_one))
    (fun x => (SchwartzMap.norm_le_seminorm ℂ g x).trans (le_add_of_nonneg_right zero_le_one))

theorem region_signal (s : BoxMargin X) : Signal X := by
  obtain ⟨K,L,t,b,hb,r⟩ := s
  obtain ⟨p,c,hp,hc,l⟩ := (rectangles_iff _).mp r
  obtain ⟨f,g,z,u,v,_⟩ := t.enlarge X.d_pos
  refine ⟨p,c,hp,hc,detect_single z.sep hb ?_⟩
  filter_upwards [l,hp.tendsto_atTop.eventually a] with i s m
  exact s.mono fun N w => (w.trans (measure_lower _ m z u v)).trans (Complex.re_le_norm _)

theorem boxes_iff : Signal X ↔ BoxMargin X := ⟨lower_region a,region_signal a⟩

end ExactContacts.Marked
