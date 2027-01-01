import ChargeLimit.NeutralSmear

/-! A uniform estimate in the units of the calibrated test. Only the
price after division, including both column and external factors, matters. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Neutral
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}
open Separated (ward Slow smear radius SpaceGap series)
open Susceptibility (Window)

variable {P : Regulators} {l : Fin 1 → Paper.Field} {u v d : ℕ → ℂ} {e : Option Bool}
  {g : 𝓢(Points 2,ℂ)} {K : Set (Points 2)} {α : Fin 4} {r : Fin 2}

def expense (P : Regulators) (u v d : ℕ → ℂ) (l : Fin 1 → Paper.Field) (α : Fin 4)
    (n : ℕ) :=
  ‖ward (P.β n) (P.a n)‖ * amount (u n) (v n) (P.N n) (P.β n) P.c (P.Z n) l α / ‖d n‖

theorem uniform (h : P.Scaling) (hw : Window P) (hl : (l 0).fermionic)
    (hs : Slow P (expense P u v d l α)) (e : Option Bool)
    (r : Fin 2) (hc : IsCompact K) (ho : K ⊆ chamber 2)
    {B : Set 𝓢(Points 2,ℂ)} (hb : Bornology.IsVonNBounded ℂ B)
    (ht : ∀ g ∈ B, tsupport g ⊆ K) :
    TendstoUniformlyOn (fun n g => series P h.cutoff u v e α r l g n / d n)
      (fun _ => 0) atTop B := by
  obtain ⟨δ,hd,hg⟩ := Separated.gap hc ho
  obtain ⟨R,hR⟩ := Separated.box hc
  obtain ⟨C,_,hC⟩ := Cubes.bounded_controls hb (Cubes.degree 2) 0
  let D := 3^Cubes.degree 2 * C * Cubes.mass 2
  have hi := (Separated.decay hs.absolute (fun _ => abs_nonneg _) hd).const_mul D
  rw [mul_zero] at hi
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hw,h.spacing.eventually (gt_mem_nhds zero_lt_one),
    h.period.eventually (eventually_gt_atTop (4*R)),hi.eventually (gt_mem_nhds hε)]
    with n hn ha hr he
  intro g hg'
  rw [dist_zero_left,norm_div,series,norm_mul]
  have ha' := smear_bound (e:=e) (h.parity n) hl (u n) (v n) (P.β n) h.cutoff hn α r
    (h.positive n) ha.le hr hR hd hg (ht g hg') (hC g hg')
  have hp : 0 ≤ expense P u v d l α n :=
    div_nonneg (mul_nonneg (norm_nonneg _) (amount_nonneg _ _ _ h.cutoff hn _ _ _))
      (norm_nonneg _)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (norm_nonneg _))
    (norm_nonneg _)).trans_lt ?_
  refine lt_of_eq_of_lt ?_ he
  rw [abs_of_nonneg hp]
  unfold D expense
  ring

end ChargeLimit.Neutral
