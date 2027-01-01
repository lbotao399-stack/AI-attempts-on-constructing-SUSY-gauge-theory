import LatticeDag.XiTransfer

/-!
# Shrinking supports over a compact set of centers

The admissible region can be an arbitrary open set containing all
centers. The pair of scaled fields still has to avoid nonzero periods.
For this it suffices to bound their relative displacement.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology GoT LatticeGap.Xi LatticeDag.Xi

theorem uniform {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {U : Set (ℝ × Y)} (hU : IsOpen U) (h : ∀ z ∈ K, (0,z) ∈ U)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ z ∈ K, (r j,z) ∈ U := by
  have inc : ({0} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    change a = 0 at ha
    exact ha.symm ▸ h z hz
  obtain ⟨u,v,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton hK hU inc
  exact (hr.eventually (hu.eventually_mem (h₁ rfl))).mono
    fun j hj z hz => h₃ ⟨hj,h₂ hz⟩

variable {r : ℕ → ℝ} {d : ℝ} {z : E4} {a : ℝ} {χ h : Test}

/-- The support calculation of Xi.scaled_support, allowing a moving
center. -/
theorem pull (e : Scaled a z χ h) {x : E4} (hx : x ∈ tsupport h) :
    a⁻¹ • (x-z) ∈ tsupport χ := by
  have sub : tsupport h ⊆ (fun y : E4 => a⁻¹ • (y-z)) ⁻¹' tsupport χ := by
    refine closure_minimal (fun y hy => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage (by fun_prop))
    intro b
    exact hy (by rw [e,b,mul_zero])
  exact sub hx

theorem locate (ha : 0 < a) (e : Scaled a z χ h) {x : E4} (hx : x ∈ tsupport h) :
    ∃ u ∈ tsupport χ, z + a • u = x :=
  ⟨_,pull e hx,by rw [smul_inv_smul₀ ha.ne',add_sub_cancel]⟩

theorem compact_scaled (ha : 0 < a) (e : Scaled a z χ h) (hc : HasCompactSupport χ) :
    HasCompactSupport h :=
  (hc.isCompact.image (show Continuous fun u : E4 => z + a • u by fun_prop)).of_isClosed_subset
    (isClosed_tsupport _) fun _ hx => locate ha e hx

theorem inside (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ j, 0 < r j)
    (hc : HasCompactSupport χ) {K U : Set E4} (hK : IsCompact K) (hu : IsOpen U)
    (hk : K ⊆ U) :
    ∀ᶠ j in atTop, ∀ z ∈ K, ∀ h : Test, Scaled (r j) z χ h → tsupport h ⊆ U := by
  let f (b : ℝ × E4 × E4) := b.2.1 + b.1 • b.2.2
  have hf : Continuous f := by unfold f; fun_prop
  have tiny := uniform (hK.prod hc.isCompact) (hu.preimage hf)
    (fun p hb => show p.1 + (0 : ℝ) • p.2 ∈ U by simpa using hk hb.1) hr
  filter_upwards [tiny] with j hj z hz h e x hx
  obtain ⟨u,hu,rfl⟩ := locate (hp j) e hx
  exact hj (z,u) ⟨hz,hu⟩

theorem short_range (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ j, 0 < r j)
    {χ₁ χ₂ : Test} (c₁ : HasCompactSupport χ₁) (c₂ : HasCompactSupport χ₂)
    (hd : 0 < d) :
    ∀ᶠ j in atTop, ∀ (z : E4) (h₁ h₂ : Test), Scaled (r j) z χ₁ h₁ → Scaled (r j) z χ₂ h₂ →
      ∀ x ∈ tsupport h₁, ∀ y ∈ tsupport h₂, ‖x - y‖ < d := by
  let f (b : ℝ × E4 × E4) := ‖b.1 • b.2.1 - b.1 • b.2.2‖
  have hf : Continuous f := by unfold f; fun_prop
  have tiny := uniform (c₁.isCompact.prod c₂.isCompact)
    (isOpen_lt hf (continuous_const (y := d))) (fun p _ => by simp [f,hd]) hr
  filter_upwards [tiny] with j hj z h₁ h₂ e₁ e₂ x hx y hy
  obtain ⟨u,hu,rfl⟩ := locate (hp j) e₁ hx
  obtain ⟨v,hv,rfl⟩ := locate (hp j) e₂ hy
  rw [add_sub_add_left_eq_sub]
  exact hj (u,v) ⟨hu,hv⟩

theorem short_apart {x y : E4} (ne : x ≠ y) (h : ‖x - y‖ < d) : Apart d x y := by
  intro k
  by_contra! h₁
  apply ne
  ext μ
  have eq : x μ - y μ = d * k μ := by rw [h₁ μ,add_sub_cancel_left]
  by_cases t : k μ = 0
  · rw [h₁ μ,t,Int.cast_zero,mul_zero,add_zero]
  have hd := lt_of_le_of_lt (norm_nonneg _) h
  have one : (1 : ℝ) ≤ |(k μ : ℝ)| := by exact_mod_cast Int.one_le_abs t
  have b : |x μ - y μ| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) μ
  rw [eq,abs_mul,abs_of_pos hd] at b
  have bad := (mul_le_mul_of_nonneg_left one hd.le).trans_lt (b.trans_lt h)
  rw [mul_one] at bad
  exact (lt_irrefl d bad).elim

#print axioms SectorGap.Fit.uniform
#print axioms SectorGap.Fit.pull
#print axioms SectorGap.Fit.locate
#print axioms SectorGap.Fit.compact_scaled
#print axioms SectorGap.Fit.inside
#print axioms SectorGap.Fit.short_range
#print axioms SectorGap.Fit.short_apart
end SectorGap.Fit
