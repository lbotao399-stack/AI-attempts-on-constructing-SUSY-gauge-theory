import XuGap.TensorBoost

/-!
# No null contribution, without disintegration

For a rank-three tensor the square of the boost costs n^6. The
spectral mass below 3E/n costs n^(-10), so even a cubic mesh suffices.
The set with time coordinate zero is treated separately.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal
namespace XuGap

def interiorBand (E : ℝ) := {p : ℝ × Spatial | ‖p.2‖ < p.1 ∧ p.1 ≤ E}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : TensorVacuum H)

theorem TensorVacuum.no_null {C r E : ℝ} (hr : 0 < r) (h : T.growth C r)
    (he : 0 < E) (i : TensorIndex) : T.μ i (puncturedBand E) = 0 := by
  refine measure_mono_null ?_ ((T.squared h).null_zero (d := 1) rfl (by decide)
    (by positivity) hr i he)
  intro p hp
  exact ⟨⟨hp.2.2.le,hp.2.1⟩,by rw [massSquare,hp.2.2,sub_self]⟩

theorem TensorVacuum.no_vertex {C r : ℝ} (hr : 0 < r) (h : T.growth C r)
    (i : TensorIndex) : T.μ i (energySet 0) = 0 := by
  have lim : Tendsto (fun b : ℝ => (C*b^5)^2) (𝓝[>] 0) (𝓝 0) := by
    have hl : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((hl.pow 5).const_mul C).pow 2
  have t := ENNReal.tendsto_ofReal lim
  rw [ENNReal.ofReal_zero] at t
  apply le_bot_iff.mp
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with b hb hb'
  have bp : 0 < b := hb
  refine (measure_mono (show energySet 0 ⊆ energySet b from fun _ hp => le_trans hp bp.le)).trans ?_
  rw [T.energy i b bp]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h b bp (le_of_lt hb') i) _)

theorem TensorVacuum.interior {C r E : ℝ} (hr : 0 < r) (h : T.growth C r)
    (he : 0 < E) (i : TensorIndex)
    (cone : T.μ i {p | p.1 < ‖p.2‖} = 0) :
    T.μ i (interiorBand E) = ENNReal.ofReal (‖T.F i E‖^2) := by
  rw [← T.energy i E he]
  apply measure_eq_measure_of_null_diff (fun _ hp => hp.2)
  have sub : energySet E \ interiorBand E ⊆
      energySet 0 ∪ puncturedBand E ∪ {p : ℝ × Spatial | p.1 < ‖p.2‖} := by
    rintro p ⟨hp,hp'⟩
    by_cases hz : p.1 ≤ 0
    · exact Or.inl (Or.inl hz)
    rcases lt_trichotomy p.1 ‖p.2‖ with hlt|eq|hgt
    · exact Or.inr hlt
    · exact Or.inl (Or.inr ⟨lt_of_not_ge hz,hp,eq.symm⟩)
    exact False.elim (hp' ⟨hgt,hp⟩)
  exact measure_mono_null sub
    (measure_union_null (measure_union_null (T.no_vertex hr h i) (T.no_null hr h he i)) cone)

#print axioms XuGap.TensorVacuum.no_null
#print axioms XuGap.TensorVacuum.no_vertex
#print axioms XuGap.TensorVacuum.interior
end XuGap
