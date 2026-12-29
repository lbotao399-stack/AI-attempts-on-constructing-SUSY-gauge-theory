import EdgeSymbol

/-!
# Strong endpoint limit in the original joint calculus

Here the hypothesis is a lower mass bound on the joint support.
No discreteness of the spectrum or second gap above the edge is used.
-/
noncomputable section
open Filter Topology MeasureTheory
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

theorem JointSpectrum.read_on_support {f g : FourMomentum → ℂ}
    (hf : BoundedSymbol f) (hg : BoundedSymbol g)
    (h : ∀ p ∈ jointSupport S.μ, f p = g p) :
    S.read f = S.read g := by
  ext v
  have zero : (∫ p, ‖f p - g p‖^2 ∂S.μ v) = 0 := by
    refine Eq.trans (b := ∫ _ : FourMomentum, (0 : ℝ) ∂S.μ v) ?_ (by simp)
    apply integral_congr_ae
    filter_upwards [S.ae_jointSupport v] with p hp
    simp [h p hp]
  rw [← S.square (hf.diff hg) v, S.sub hf hg, ContinuousLinearMap.sub_apply,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at zero
  exact zero

private theorem energy_alternative {e : ℝ} (he : 0 < e)
    (mass : ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2)
    (p : FourMomentum) (hp : p ∈ jointSupport S.μ) : p = 0 ∨ e ≤ p.1 := by
  rcases mass p hp with h | h
  · exact Or.inl h
  right
  have h0 := (norm_nonneg _).trans (S.support_future p hp)
  nlinarith [sq_nonneg ‖p.2‖]

theorem JointSpectrum.edgeMultiplier_eq {e : ℝ} (he : 0 < e)
    (mass : ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2) :
    S.read (edgeMultiplier e) = (Real.exp e : ℂ) • (S.buffer - S.cut 0) := by
  have h : BoundedSymbol (edgeMultiplier e) := by
    simpa only [pow_one] using edge_powers_bounded e 1
  rw [buffer, cut, ← S.sub bufferSymbol_bounded (energySymbol_bounded 0),
    ← S.scale _ (bufferSymbol_bounded.diff (energySymbol_bounded 0))]
  apply S.read_on_support h ((bufferSymbol_bounded.diff (energySymbol_bounded 0)).scale _)
  intro p hp
  rcases energy_alternative S he mass p hp with rfl | hpe
  · simp [edgeMultiplier, energySymbol, bufferSymbol, not_le.mpr he]
  simp only [edgeMultiplier, if_pos hpe, energySymbol, if_neg (not_le.mpr (he.trans_le hpe)),
    sub_zero, bufferSymbol, max_eq_left (he.le.trans hpe), ← Complex.ofReal_mul, ← Real.exp_add,
    sub_eq_add_neg, neg_zero, add_zero]

theorem JointSpectrum.edgeLevel_eq {e : ℝ} (he : 0 < e)
    (mass : ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2) :
    S.read (edgeLevel e) = S.cut e - S.cut 0 := by
  rw [cut, cut, ← S.sub (energySymbol_bounded e) (energySymbol_bounded 0)]
  apply S.read_on_support (edgeLevel_bounded e)
    ((energySymbol_bounded e).diff (energySymbol_bounded 0))
  intro p hp
  rcases energy_alternative S he mass p hp with rfl | hpe
  · simp [edgeLevel, energySymbol, he.le, he.ne]
  rcases hpe.eq_or_lt with eq | lt
  · simp [edgeLevel, energySymbol, ← eq, not_le.mpr he]
  simp [edgeLevel, energySymbol, not_le.mpr lt, not_le.mpr (he.trans lt), lt.ne']

theorem JointSpectrum.edge_limit {e : ℝ} (he : 0 < e)
    (mass : ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2) (x : H) :
    Tendsto (fun n : ℕ => (((Real.exp e : ℂ) • (S.buffer - S.cut 0)) ^ n) x)
      atTop (𝓝 ((S.cut e - S.cut 0) x)) := by
  rw [← S.edgeMultiplier_eq he mass, ← S.edgeLevel_eq he mass]
  exact S.edge_read_limit e x

#print axioms XuGap.JointSpectrum.read_on_support
#print axioms XuGap.JointSpectrum.edgeMultiplier_eq
#print axioms XuGap.JointSpectrum.edgeLevel_eq
#print axioms XuGap.JointSpectrum.edge_limit
end XuGap
