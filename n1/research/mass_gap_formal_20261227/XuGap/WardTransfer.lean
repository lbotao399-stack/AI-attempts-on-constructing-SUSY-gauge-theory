import XuGap.WardStability
import XuGap.WardSmoothing

/-!
# Transferring a scalar without constructing a second continuum state

Here the first filter describes the collision and the second the
regulated auxiliary observations. Each primitive is fixed before
the limit in the second filter. The norm bound may start at a
different index for each tested field.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {V W E Y D : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
variable {α β : Type} {l : Filter α} {p : Filter β}
    {i : V →ₗ[ℂ] E} {q : V →ₗ[ℂ] W} {d : Y →ₗ[ℂ] E}
    {a : W →L[ℂ] D} {b : α → W →L[ℂ] D}
    {x : α → V} {m : α → β → E →ₗ[ℂ] ℂ} {P : β → ℂ} {ξ : ℂ} {C : ℝ}

structure AuxiliaryRead (l : Filter α) (p : Filter β)
    (i : V →ₗ[ℂ] E) (d : Y →ₗ[ℂ] E) (x : α → V)
    (m : α → β → E →ₗ[ℂ] ℂ) (P : β → ℂ) (ξ : ℂ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bounded : ∀ᶠ r in l, ∀ z, ∀ᶠ n in p, ‖m r n z‖ ≤ C * ‖z‖
  ward : ∀ᶠ r in l, ∀ y, Tendsto (fun n => m r n (d y)) p (𝓝 0)
  common : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in l, ∀ᶠ n in p,
    ‖P n - ξ - m r n (i (x r))‖ < δ

theorem ward_split_norm (A B F : ℂ) :
    ‖A‖ ≤ ‖A-B‖ + ‖B-F‖ + ‖F‖ := by
  have h := norm_add_le (A-B) (B-F)
  have t := norm_add_le (A-B+(B-F)) F
  rw [show A-B+(B-F)+F = A by abel] at t
  exact t.trans (add_le_add_right h _)

theorem AuxiliaryRead.transfer [l.NeBot] [FiniteDimensional ℂ W] [FiniteDimensional ℂ D]
    (f : AuxiliaryRead l p i d x m P ξ C)
    (g : WardExact i q d) (ha : Function.Injective a)
    (hb : Tendsto b l (𝓝 a))
    (t : Tendsto (fun r => b r (q (x r))) l (𝓝 0)) :
    Tendsto P p (𝓝 ξ) := by
  obtain ⟨K,_,e⟩ := g.measured ha hb
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have hd : 0 < δ/3 := by positivity
  have lim : Tendsto (fun r => C * (K * ‖b r (q (x r))‖)) l (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using (t.norm.const_mul K).const_mul C
  obtain ⟨r,hr,br,wr,mr,sr⟩ :=
    (e.and (f.bounded.and (f.ward.and ((f.common _ hd).and
      (lim.eventually (gt_mem_nhds hd)))))).exists
  obtain ⟨y,hy⟩ := hr (x r)
  filter_upwards [br (i (x r) - d y),mr,Metric.tendsto_nhds.mp (wr y) _ hd] with n hn en yn
  rw [dist_eq_norm] at yn ⊢
  rw [sub_zero] at yn
  have z := hn.trans ((mul_le_mul_of_nonneg_left hy f.nonneg).trans sr.le)
  rw [map_sub] at z
  exact (ward_split_norm (P n-ξ) (m r n (i (x r))) (m r n (d y))).trans_lt (by
    linarith only [yn,en,z])

#print axioms XuGap.ward_split_norm
#print axioms XuGap.AuxiliaryRead.transfer
end XuGap
