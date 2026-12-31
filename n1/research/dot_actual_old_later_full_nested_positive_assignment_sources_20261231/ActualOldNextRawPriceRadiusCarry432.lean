import ActualOldLaterConditionalRawPrice432

/-! Next raw positive price carries the prior physical
output radius exactly once. Under the true relative
schedule ρ_new≤h_old no additional h-priced mass is lost;
larger radii require the original recovery schedule. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {Out Mark:Type}[Fintype Out][LinearOrder Out][Fintype Mark]

theorem actualOldNextRawPriceWeightedMass_le432
    (hOld ρNew rmark:ℝ)(hh:0<hOld)(hρ:0≤ρNew)(hLe:ρNew≤hOld)(hrmark:0≤rmark)
    (p:Finset Mark→Finset Out→ℝ)(hp:∀J out,0≤p J out):
    (∑J:Finset Mark,rmark^J.card*∑out:Finset Out,
        ρNew^out.card*(p J out/hOld^out.card))≤
      ∑J:Finset Mark,rmark^J.card*∑out:Finset Out,p J out:=by
  apply Finset.sum_le_sum
  intro J _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hrmark _)
  apply Finset.sum_le_sum
  intro B _
  rw [show ρNew^B.card*(p J B/hOld^B.card)=(ρNew/hOld)^B.card*p J B from by rw [div_pow];ring]
  have h0:0≤ρNew/hOld:=div_nonneg hρ hh.le
  have h1:ρNew/hOld≤1:=(div_le_iff₀ hh).mpr (by simpa using hLe)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1)
    (hp J B)

end
end Step17Source.Occupied.Marked
