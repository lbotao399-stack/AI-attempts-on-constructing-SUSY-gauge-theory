import SelectedSector.PlaneLimit

/-! A residual measured in the moving Hilbert norm suffices to pass
the image inclusion to the limit. Neither the shell coefficients nor
the primitive which realizes an approximant need be bounded. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem three_planes (K : ℕ → Submodule ℂ V) (B Z : ℕ → Submodule ℂ H) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (PlaneLimit (K ∘ φ)) ∧
      Nonempty (PlaneLimit (B ∘ φ)) ∧ Nonempty (PlaneLimit (Z ∘ φ)) := by
  obtain ⟨f,hf,⟨D⟩⟩ := plane_limit K
  obtain ⟨g,hg,⟨F⟩⟩ := plane_limit (B ∘ f)
  obtain ⟨r,hr,⟨R⟩⟩ := plane_limit (Z ∘ f ∘ g)
  exact ⟨f ∘ g ∘ r,hf.comp (hg.comp hr),⟨D.along (hg.comp hr)⟩,⟨F.along hr⟩,⟨R⟩⟩

variable {K : ℕ → Submodule ℂ V} {B : ℕ → Submodule ℂ H}

theorem PlaneLimit.incidence (D : PlaneLimit K) (G : PlaneLimit B)
    {f : ℕ → V →L[ℂ] H} {a : V →L[ℂ] H} (hf : Tendsto f atTop (𝓝 a))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ x ∈ K n, ∃ y ∈ B n, ‖y - f n x‖ ≤ r n * ‖x‖)
    (x : V) (hx : x ∈ D.space) : a x ∈ G.space := by
  let u := fun n => plane (K n) x
  have hu : Tendsto u atTop (𝓝 x) := D.lift hx
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have e (n : ℕ) : ∃ y ∈ B n, m ≤ n → ‖y - f n (u n)‖ ≤ r n * ‖u n‖ := by
    by_cases he : m ≤ n
    · obtain ⟨y,hy,k⟩ := hm n he _ (plane_inside _ x)
      exact ⟨y,hy,fun _ => k⟩
    exact ⟨0,Submodule.zero_mem _,fun k => (he k).elim⟩
  choose y hy eh using e
  have hr' := hr.mul hu.norm
  rw [zero_mul] at hr'
  have ht : Tendsto (fun n => y n - f n (u n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop m).mono eh) hr')
  apply G.contains hy
  simpa only [sub_add_cancel,zero_add] using ht.add (apply_limit hf hu)

theorem PlaneLimit.outgoing {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (D : PlaneLimit K) {f : ℕ → V →L[ℂ] Y} {a : V →L[ℂ] Y} (hf : Tendsto f atTop (𝓝 a))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ x ∈ K n, ‖f n x‖ ≤ r n * ‖x‖)
    (x : V) (hx : x ∈ D.space) : a x = 0 := by
  have ht := D.lift hx
  have he := hr.mul ht.norm
  rw [zero_mul] at he
  exact tendsto_nhds_unique (apply_limit hf ht)
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (h.mono fun _ e => e _ (plane_inside _ x)) he))

#print axioms XuGap.SelectedSector.three_planes
#print axioms XuGap.SelectedSector.PlaneLimit.incidence
#print axioms XuGap.SelectedSector.PlaneLimit.outgoing
end XuGap.SelectedSector
