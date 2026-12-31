import KernelJets.Six

/-! The channel weight multiplies each raw row once. The selected current and mean have their original opposite signs and already contain their square-root weights. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {u : E} {D P L T : ℝ}
open ActualSixPhysicalRows851 ActualEnergyOccurrence851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    {U : E → Rows F B C K}
variable {H A : Type} (w : H → ℝ) (sel : H → A → Bool)
    {M : E → H → Rows F B C K} {cur mean : E → H → A → ℝ}
    (weight : ∀ i, ‖w i‖ ≤ 1)
    (r : ∀ h, Physical N u D P T (fun a => M a h))
    (hc : ∀ h i, priced N u D (P*T) (fun a => cur a h i))
    (hm : ∀ h i, priced N u D (P*T) (fun a => mean a h i))

omit [DecidableEq C] in
theorem half_cost (p : Physical N u D P T U) {f : E → ℝ}
    (h : priced N u D (P*T) f) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2) (fun a => (f a)^2/2) := by
  refine raw_relax (a := 1/2) (by norm_num) ?_ p.rate
  convert! half (square (first_cost p h)) using 1
  ring

omit [DecidableEq C] in
theorem empty_cost (p : Physical N u D P T U) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2) (fun _ => (0:ℝ)) := by
  have h := speed_nn p.rate
  exact relax (constant _ _ _) le_rfl (by positivity) (norm_nonneg _) (by rw [norm_zero]; positivity)

include weight r hc hm in
theorem affine_cost (l : EnergyRow H F B C K A) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2)
      (fun a => energyValue (M a) w sel (cur a) (mean a) l) := by
  rcases l with ⟨h,i|i|i⟩
  · simpa only [one_mul,energyValue] using by_const (weight h) (physical_energy (r h) i)
  · simp only [energyValue]
    split
    · have q := by_const (a := -1) (B := 1) (by norm_num) (half_cost (r h) (hc h i))
      simpa only [one_mul,neg_one_mul,neg_div] using q
    exact empty_cost (r h)
  · simp only [energyValue]
    split
    · exact half_cost (r h) (hm h i)
    exact empty_cost (r h)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.half_cost
#print axioms XuGap.KernelJets.empty_cost
#print axioms XuGap.KernelJets.affine_cost
