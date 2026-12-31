import ChargeLimit.ShellReserve

/-! The Ward-scaled centered response vanishes uniformly on bounded
joint Schwartz sets with common support in a compact subset of the chamber. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

variable {P : Regulators} {l : Fin k → Paper.Field} {u v : ℕ → ℂ} {e : Option Bool}
  {g : 𝓢(Points (k+1),ℂ)} {K : Set (Points (k+1))} {α : Fin 4} {r : Fin (k+1)}

def series (P : Regulators) (hc : IsCutoff P.c) (u v : ℕ → ℂ) (e : Option Bool)
    (α : Fin 4) (r : Fin (k+1)) (l : Fin k → Paper.Field)
    (g : 𝓢(Points (k+1),ℂ)) (n : ℕ) :=
  ward (P.β n) (P.a n) * smear (P.N n) (P.a n) (u n) (v n) e (P.β n) hc (P.Z n) l α r g

def Allowed (P : Regulators) (e : Option Bool) :=
  ∀ᶠ n in atTop, Permitted (P.N n) P.c e

theorem uniform (h : P.Scaling) (hp : Allowed P e) (hs : Slow P (price P u v l α))
    (r : Fin (k+1)) (hc : IsCompact K) (ho : K ⊆ chamber (k+1))
    {B : Set 𝓢(Points (k+1),ℂ)} (hb : Bornology.IsVonNBounded ℂ B)
    (ht : ∀ g ∈ B, tsupport g ⊆ K) :
    TendstoUniformlyOn (fun n g => series P h.cutoff u v e α r l g n)
      (fun _ => 0) atTop B := by
  obtain ⟨δ,hd,hg⟩ := gap hc ho
  obtain ⟨R,hR⟩ := box hc
  obtain ⟨C,_,hC⟩ := Cubes.bounded_controls hb (Cubes.degree (k+1)) 0
  let D := 3^Cubes.degree (k+1) * C * Cubes.mass (k+1)
  have hi := (decay hs (price_nonneg h u v l α) hd).const_mul D
  rw [mul_zero] at hi
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hp,h.spacing.eventually (gt_mem_nhds zero_lt_one),
    h.period.eventually (eventually_gt_atTop (4*R)),hi.eventually (gt_mem_nhds hε)]
    with n hn ha hr he
  intro g hg'
  rw [dist_zero_left,series,norm_mul]
  have ha' := smear_bound (Z:=P.Z n) (l:=l) (u n) (v n) (P.β n) h.cutoff hn α r (h.positive n) ha.le hr ho
    hR hd hg (ht g hg') (hC g hg')
  refine (mul_le_mul_of_nonneg_left ha' (norm_nonneg _)).trans_lt ?_
  refine lt_of_eq_of_lt ?_ he
  unfold D price
  ring

end ChargeLimit.Separated
