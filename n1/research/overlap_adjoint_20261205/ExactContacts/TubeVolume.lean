import ExactContacts.GaugeTube

/-!
# Bounding the volume of all gauge images at once
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open scoped Matrix.L2OpNorm
variable (U : Config n) (r : ℝ)

theorem gauge_chord (A : Config n) {g h : Site n → SU2} (t : h ∈ siteBox g r)
    (l : Link n) :
    ‖fundamental (gaugeMove h A l) - fundamental (gaugeMove g A l)‖ < 2*r := by
  let V := fun u : SU2 => LatticeDag.Periodic.step l.1 l.2 * u⁻¹ *
    (LatticeDag.Periodic.step l.1 l.2)⁻¹
  let y := advance l.1 l.2
  have u (x : Site n) : ‖fundamental (h x) - fundamental (g x)‖ < r := t x (Set.mem_univ _)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (fundamental (g l.1 * A l * V (h y))) _).trans_lt ?_
  change ‖fundamental (h l.1 * A l * V (h y)) - _‖ +
    ‖_ - fundamental (g l.1 * A l * V (g y))‖ < _
  rw [chord_right,chord_right,chord_left]
  dsimp only [V]
  rw [chord_right,chord_left,chord_inverse,two_mul]
  exact add_lt_add (u _) (u _)

theorem tube_contains {A : Config n} {g : Site n → SU2} (a : gaugeMove g A ∈ patch U r) :
    siteBox g r ⊆ {h | gaugeMove h A ∈ patch U (3*r)} := by
  intro h t
  apply (patch_mem _ _ _).mpr
  intro l
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fundamental (gaugeMove g A l)) _).trans_lt ?_
  rw [show 3*r = 2*r+r by ring]
  exact add_lt_add (gauge_chord r A t l) ((patch_mem _ _ _).mp a l)

open scoped Classical

theorem tube_volume :
    (linkMeasure n).real (tube U r) * linkFraction r ^ (n^4) ≤
      linkFraction (3*r) ^ (4*n^4) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  let T : Set (Config n × (Site n → SU2)) := {z | gaugeMove z.2 z.1 ∈ patch U (3*r)}
  have t : MeasurableSet T :=
    (gauge_move_continuous.measurable.comp measurable_swap) (patch_measurable _ _)
  let H := fun (A : Config n) (g : Site n → SU2) => T.indicator (fun _ => (1:ℝ)) (A,g)
  have a : Integrable (Function.uncurry H) ((linkMeasure n).prod (siteHaar n)) :=
    (integrable_const _).indicator t
  have b (g : Site n → SU2) : (∫ A, H A g ∂linkMeasure n) = linkFraction (3*r) ^ (4*n^4) := by
    change (∫ A, ((gaugeEquiv g) ⁻¹' patch U (3*r)).indicator 1 A ∂linkMeasure n) = _
    rw [integral_indicator_one ((gaugeEquiv g).measurable (patch_measurable _ _)),
      (gauge_move_preserving g).measureReal_preimage (patch_measurable _ _).nullMeasurableSet,
      patch_count]
  have c (A : Config n) : (tube U r).indicator (fun _ => linkFraction r ^ (n^4)) A ≤
      ∫ g, H A g ∂siteHaar n := by
    let s := {g | gaugeMove g A ∈ patch U (3*r)}
    have m : MeasurableSet s :=
      (gauge_move_continuous.measurable.comp (measurable_id.prodMk measurable_const))
        (patch_measurable _ _)
    change _ ≤ ∫ g, s.indicator 1 g ∂siteHaar n
    rw [integral_indicator_one m,Set.indicator_apply]
    split
    next p =>
      obtain ⟨g,e⟩ := p
      rw [← site_volume g r]
      exact measureReal_mono (tube_contains U r e)
    exact measureReal_nonneg
  have z := integral_mono ((integrable_const _).indicator (tube_open U r).measurableSet)
    a.integral_prod_left c
  rw [integral_indicator (tube_open U r).measurableSet,setIntegral_const,smul_eq_mul] at z
  change _ ≤ ∫ A, ∫ g, H A g ∂siteHaar n ∂linkMeasure n at z
  rw [integral_integral_swap a] at z
  simp_rw [b] at z
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using z

end ExactContacts.Marked
