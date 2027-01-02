import GoldTight

/-! # Uniform compactness of normalized vacuum densities

After one block the vacuum is a continuous gauge density, bounded above
and below in terms of the final coupling on the retained mesh. This
statement requires no estimate on diagonal products.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

def retainedVacua (a : Side) (D : ℝ) : Set C(GaugeField (a*2),ℂ) :=
  let A := 2 * D * Fintype.card (Edge (Site (More a)))
  {g | (∀ V, 0 ≤ g V ∧ 1 ≤ Real.exp A * ‖g V‖ ∧ ‖g V‖ ≤ Real.exp A) ∧
    (∀ V W, ‖g V - g W‖ ≤ A * Real.exp A * dist V W)}

private theorem closed_vacuum_bounds {X : Type} [MetricSpace X] (A : ℝ) :
    IsClosed {g : C(X,ℂ) | (∀ V, 0 ≤ g V ∧ 1 ≤ Real.exp A * ‖g V‖ ∧ ‖g V‖ ≤ Real.exp A) ∧
      (∀ V W, ‖g V - g W‖ ≤ A * Real.exp A * dist V W)} := by
  rw [Set.setOf_and]
  apply IsClosed.inter
  · rw [Set.setOf_forall]
    refine isClosed_iInter fun V => ?_
    rw [Set.setOf_and,Set.setOf_and]
    exact (isClosed_le continuous_const (continuous_eval_const V)).inter
      ((isClosed_le continuous_const (continuous_const.mul (continuous_eval_const V).norm)).inter
       (isClosed_le (continuous_eval_const V).norm continuous_const))
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun V => isClosed_iInter fun W =>
      isClosed_le ((continuous_eval_const V).sub (continuous_eval_const W)).norm continuous_const

theorem retainedVacua_compact (a : Side) (D : ℝ) :
    UniformEquicontinuous ((↑) : retainedVacua a D → GaugeField (a*2) → ℂ) ∧
      IsCompact (retainedVacua a D) := by
  let A := 2 * D * Fintype.card (Edge (Site (More a)))
  have hc : IsClosed (retainedVacua a D) := closed_vacuum_bounds A
  have h := continuous_map_compact (C:=Real.exp A) (L:=A * Real.exp A) (retainedVacua a D)
    (fun _ hf => ⟨fun u => (hf.1 u).2.2,hf.2⟩)
  rw [hc.closure_eq] at h
  exact h

private theorem complex_nonneg_integral {X : Type} [MeasurableSpace X] {μ : Measure X} {z : X → ℂ}
    (hn : ∀ x, 0 ≤ z x) : 0 ≤ ∫ x, z x ∂μ := by
  have he : (∫ x, z x ∂μ) = ((∫ x, ‖z x‖ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x => Complex.eq_coe_norm_of_nonneg (hn x))
  rw [he,Complex.zero_le_real]
  exact integral_nonneg fun _ => norm_nonneg _

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)
    {D : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D)
include hD

theorem goldPush_vacuum (lag : ℕ) {z : Orbit (cell m B R.L (i+(d+1))) → ℂ}
    (hz : Integrable z (city _)) (hn : ∀ u, 0 ≤ z u) (hne : (∫ u, z u ∂city _) ≠ 0) :
    ∃ g ∈ retainedVacua (cell m B R.L i) D,
      (∀ s, g (readLinks s) = goldPush G m B β i (d+1) lag z s / ∫ u, z u ∂city _) ∧
      (∫ s, g (readLinks s) ∂city _) = 1 := by
  let c := ∫ u, z u ∂city _
  have hc : 0 ≤ c := complex_nonneg_integral hn
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr hne
  obtain ⟨f,hf⟩ := goldPush_continuous G m B β i d lag hz
  let g : C(GaugeField (cell m B R.L i * 2),ℂ) :=
    ⟨fun V => f V / c,f.continuous.div_const c⟩
  let u := fun V : GaugeField (cell m B R.L i * 2) =>
    (show Orbit (cell m B R.L i) from (portLinks V,Classical.arbitrary _))
  have he (V) : g V = goldPush G m B β i (d+1) lag z (u V) / c := by
    rw [hf]
    rfl
  have hg (s) : g (readLinks s) = goldPush G m B β i (d+1) lag z s / c := by
    rw [hf]
    rfl
  refine ⟨g,?_,hg,?_⟩
  · constructor
    · intro V
      obtain ⟨hb,hl⟩ := goldPush_range G m B β i hD d lag hz hn (u V)
      rw [he,norm_div,← mul_div_assoc,le_div_iff₀ hp,div_le_iff₀ hp,one_mul]
      exact ⟨div_nonneg (goldPush_nonneg G m B β i (d+1) lag hn _) hc,hl,hb⟩
    · intro V W
      have h := goldPush_lipschitz G m B β i d hD lag hz (u V) (u W)
      rw [← gold_positive_integral hn] at h
      rw [he,he,← sub_div,norm_div,div_le_iff₀ hp,mul_right_comm _ (Real.exp _)]
      exact h
  · simp_rw [hg]
    rw [integral_div,(goldPush_balance G m B β i (d+1) lag hz).2]
    exact div_self hne

theorem retainedBeam_vacuum {b : ℝ} {w : SU2 → ℝ}
    (h : ChiralEntry (cell m B R.L (i+(d+1))) b w)
    (z : Orbit (cell m B R.L i) → ℂ)
    (hz : z =ᵐ[city _] retainedBeam G m B β i (d+1) b w (fun _ => 1)) :
    let c := ∫ s, z s ∂city _
    c ≠ 0 ∧ ∃ g ∈ retainedVacua (cell m B R.L i) D,
      (∀ᵐ s ∂city _, g (readLinks s) = z s / c) ∧ (∫ s, g (readLinks s) ∂city _) = 1 := by
  intro c
  have hi := (sourceBeam_read h (tame_const 1)).1
  have hn := (sourceBeam_quotient h (tame_const 1)).1
  have he := (integral_congr_ae hz).trans (goldPush_balance G m B β i (d+1) 0 hi).2
  obtain ⟨g,hg,hq,ht⟩ := goldPush_vacuum G m B β i d hD 0 hi (sourceBeam_vacuum_nonneg h) hn
  refine ⟨ne_of_eq_of_ne he hn,g,hg,?_,ht⟩
  filter_upwards [hz] with s hs
  unfold c
  rw [hs,he]
  exact hq s

end
end Paper.Occupied
