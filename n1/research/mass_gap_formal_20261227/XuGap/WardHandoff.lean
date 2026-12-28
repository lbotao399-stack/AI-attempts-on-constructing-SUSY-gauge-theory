import XuGap.WardPaths
import XuGap.MagneticRoot

/-!
# Fixed probes, shrinking products and a common nonzero coefficient

The positive observable uses one finite list of pairs. The smooth
expansion is only used on the shrinking reference list.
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
variable {L I J : Type} [Fintype I] [Fintype J] {R : L → L → Prop}
    {S : β → L → ℂ} {z : L} {F : I → L} {w : I → ℂ} {t : J → ℂ} {U : α → J → L}

structure CollisionRead (l : Filter α) (p : Filter β)
    (i : V →ₗ[ℂ] E) (d : Y →ₗ[ℂ] E) (x : α → V)
    (m : α → β → E →ₗ[ℂ] ℂ) (Q : α → β → ℂ) (ξ : ℂ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bounded : ∀ᶠ r in l, ∀ y, ∀ᶠ n in p, ‖m r n y‖ ≤ C * ‖y‖
  fixed : ∀ᶠ r in l, ∀ y, Tendsto (fun n => m r n (d y)) p (𝓝 0)
  common : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in l, ∀ᶠ n in p,
    ‖Q r n - ξ - m r n (i (x r))‖ < δ

theorem CollisionRead.transport {Q : α → β → ℂ}
    (f : CollisionRead l p i d x m Q ξ C)
    (h : ∀ᶠ r in l, Tendsto (fun n => P n - Q r n) p (𝓝 0)) :
    AuxiliaryRead l p i d x m P ξ C := by
  refine ⟨f.nonneg,f.bounded,f.fixed,fun δ hd => ?_⟩
  filter_upwards [h,f.common (δ/2) (by positivity)] with r hr tr
  filter_upwards [tr,Metric.tendsto_nhds.mp hr (δ/2) (by positivity)] with n hn en
  rw [dist_eq_norm,sub_zero] at en
  have u := norm_sub_le_norm_sub_add_norm_sub (P n - ξ) (Q r n - ξ) (m r n (i (x r)))
  rw [sub_sub_sub_cancel_right] at u
  exact u.trans_lt (by linarith only [hn,en])

theorem CollisionRead.fixed_average
    (f : CollisionRead l p i d x m (fun r => pairAverage S (U r) t) ξ C)
    (h : WardEdges p S R) (u : ∑ i, w i = 1) (v : ∑ j, t j = 1)
    (g : ∀ i, Relation.EqvGen R (F i) z)
    (e : ∀ᶠ r in l, ∀ j, Relation.EqvGen R (U r j) z) :
    AuxiliaryRead l p i d x m (pairAverage S F w) ξ C :=
  f.transport (e.mono fun _ h' => h.compare u v g h')

#print axioms XuGap.CollisionRead.transport
#print axioms XuGap.CollisionRead.fixed_average
end XuGap
