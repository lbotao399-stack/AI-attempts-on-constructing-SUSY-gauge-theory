import ChargeLimit.ContactDefect

/-! Compactly supported tests require no joint rate condition on
volume growth, even for a power-divergent subtraction. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4} {A B : ι → ℂ}
variable {m j : ℕ}

variable {F : ι → Dual}

lemma diagonal_radius {f : 𝓢(Points 2,ℂ)} {R : ℝ}
    (hf : ∀ x ∈ tsupport f, ‖x‖ ≤ R) (x : Points 1)
    (hx : x ∈ tsupport (Cubes.diagonal f)) : ‖x‖ ≤ R := by
  have h : Function.support (Cubes.diagonal f) ⊆ Metric.closedBall 0 R := by
    intro y hy
    rw [Metric.mem_closedBall,dist_zero_right]
    let p : Fin 2 → Fin 1 := fun _ => 0
    have hp : Function.Surjective p := fun _ => ⟨0,Subsingleton.elim _ _⟩
    rw [← Cubes.repeat_norm hp y]
    exact hf _ (subset_tsupport _ hy)
  simpa only [Metric.mem_closedBall,dist_zero_right] using
    (closure_minimal h Metric.isClosed_closedBall hx)

theorem Exact.local_uniform (h : Exact l n u F A) (hs : Cubes.Scaling l n u)
    (ha : Tendsto (fun r => ‖A r‖ * u r ^ m) l (𝓝 0))
    {S : Set 𝓢(Points 2,ℂ)} (hS : Bornology.IsVonNBounded ℂ S) {R : ℝ}
    (hr : ∀ f ∈ S, ∀ x ∈ tsupport f, ‖x‖ ≤ R) :
    TendstoUniformlyOn (fun r f => subtract F A r f) (fun _ => 0) l S := by
  have hd : ∀ g ∈ Cubes.diagonal '' S, ∀ x ∈ tsupport g, ‖x‖ ≤ R := by
    rintro _ ⟨f,hf,rfl⟩
    exact diagonal_radius (hr f hf)
  have he := hs.compact (hS.image Cubes.diagonal) hd ha
  rw [Metric.tendstoUniformlyOn_iff] at he ⊢
  intro ε hε
  filter_upwards [h.rewrite,he ε hε] with r hq hu
  intro f hf
  rw [hq]
  exact hu (Cubes.diagonal f) (Set.mem_image_of_mem _ hf)

theorem Exact.compact (h : Exact l n u F A) (hs : Cubes.Scaling l n u)
    (ha : Tendsto (fun r => ‖A r‖ * u r ^ m) l (𝓝 0))
    {f : 𝓢(Points 2,ℂ)} (hf : HasCompactSupport f) :
    Tendsto (fun r => subtract F A r f) l (𝓝 0) := by
  obtain ⟨R,hR⟩ := hf.isCompact.isBounded.exists_norm_le
  have hb : Bornology.IsVonNBounded ℂ ({f} : Set 𝓢(Points 2,ℂ)) :=
    Bornology.isVonNBounded_singleton _
  exact (h.local_uniform hs ha hb (R:=R) (by simpa using hR)).tendsto_at (Set.mem_singleton f)

end ChargeLimit.Contact
