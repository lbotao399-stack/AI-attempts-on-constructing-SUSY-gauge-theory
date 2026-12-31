import TargetReconstruction.Rotation.Rate

/-! The decay of the projected stress tensor from the two rates, and `RotationFromStress` from the parts. -/

namespace TargetReconstruction.Rotation
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology
noncomputable section

/-- `(1 + log r) r⁻²` tends to zero. -/
private lemma log_small (C s : ℝ) (hs : 0 < s) : ∃ r₀ ≥ 1, ∀ r ≥ r₀, C * (1 + Real.log r) / r^2 ≤ s := by
  have h : Tendsto (fun r : ℝ => C * (1 + Real.log r) / r^2) atTop (𝓝 0) := by
    have a : Tendsto (fun r : ℝ => Real.log r / r^2) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).tendsto_div_nhds_zero
    have b : Tendsto (fun r : ℝ => (r^2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have c := (b.add a).const_mul C
    simp only [add_zero, mul_zero] at c
    exact c.congr fun r => by ring
  obtain ⟨r₀, h₀⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hs))
  exact ⟨max r₀ 1, le_max_right _ _, fun r hr => (h₀ r ((le_max_left _ _).trans hr)).le⟩

theorem genericDecay_of (p : StressIsPair) (e : StressRate) (w : WordCone) (f : WordRate) (t : TailSplit)
    {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {T : Fin 4 → Fin 4 → V} {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}
    (h : RightAngles o G) (hc : EuclideanCone o G) (l : StressLaws o G T S n) : GenericDecay o G T := by
  intro Γ hΓ ρ σ hρ k x u hx
  obtain ⟨c', hp⟩ := p V o G T S n h hc l
  obtain ⟨A, hA⟩ := e _ hp
  obtain ⟨χ, R', hF⟩ := w V o G h hc Γ hΓ ρ σ hρ k x u hx
  obtain ⟨B, r₁, _, hB⟩ := f _ χ R' hF
  obtain ⟨c, C, R, _, hT⟩ := t V o G T S n h hc l c' hp Γ hΓ ρ σ hρ k x u hx
  refine ⟨c, fun s hs => ?_⟩
  obtain ⟨r₀, h₀, small⟩ := log_small (|C| * (16 * |A|) * |B|) (s^2) (by positivity)
  refine ⟨max r₀ (max r₁ R), by positivity, fun q κ hq μ ν => ?_⟩
  have q₀ : r₀ ≤ |q κ| := (le_max_left _ _).trans hq
  have q₁ : r₁ ≤ |-q κ| := by rw [abs_neg]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hq)
  have q₂ : R ≤ |q κ| := (le_max_right _ _).trans ((le_max_right _ _).trans hq)
  set r := |q κ| with hr
  have r1 : 1 ≤ r := h₀.trans q₀
  have r0 : 0 < r := by linarith
  have hl : 0 ≤ 1 + Real.log r := by linarith [Real.log_nonneg r1]
  set X := ∑ α, ∑ β, ‖G 2 ![r • axis 3, 0] ![T α β, T α β] - c' α β α β‖
  have hX : X ≤ 16 * |A| / r^6 := by
    calc X ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, |A| / r^6 := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => (hA α β r r1).trans ?_
          gcongr; exact le_abs_self A
      _ = _ := by simp; ring
  have hX0 : 0 ≤ X := by positivity
  set Y := ‖wordPair o G Γ ρ σ x u (-(q κ) • axis κ)‖
  have hY : Y ≤ |B| * (1 + Real.log r) / r^4 := by
    refine (hB κ (-q κ) q₁).trans ?_
    rw [abs_neg, ← hr, neg_pow, show (-1:ℝ)^4 = 1 by norm_num, one_mul, ← (by norm_num : Even 4).pow_abs (q κ), ← hr]
    gcongr; exact le_abs_self B
  set Z := ‖projected o Γ ρ σ (fun y v => G (k+1) (Fin.cons q y) (Fin.cons (T μ ν) v)) x u - c μ ν‖
  have hZ : Z^2 ≤ |C| * (16 * |A| / r^6) * (|B| * (1 + Real.log r) / r^4) := by
    refine (hT q κ q₂ μ ν).trans ?_
    gcongr; exact le_abs_self C
  have k2 : (Z * r^4)^2 ≤ s^2 := by
    refine le_trans ?_ (small r q₀)
    calc (Z * r^4)^2 = Z^2 * r^8 := by ring
      _ ≤ |C| * (16 * |A| / r^6) * (|B| * (1 + Real.log r) / r^4) * r^8 := by gcongr
      _ = _ := by field_simp
  exact (sq_le_sq₀ (by positivity) hs.le).mp k2

/-- **`RotationFromStress` from the parts.** -/
theorem rotationFromStress_of (p : StressIsPair) (e : StressRate) (w : WordCone) (f : WordRate) (t : TailSplit) (i : InfinitesimalFromGeneric) (g : RotationFromInfinitesimal) :
    RotationFromStress := by
  intro V _ _ o G T S n h c l
  exact g V o G T S n h l (i V o G T S n h l (genericDecay_of p e w f t h c l))

end
end TargetReconstruction.Rotation
