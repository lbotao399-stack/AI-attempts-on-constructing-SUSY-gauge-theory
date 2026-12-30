import MassLift.Normalize
import MassLift.OrderOfLimits

/-! All labels, without time ordering or a common cutoff for all periods. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open Function
variable {R : Renormalization tr} {D : Notes tr}
/-- Orientation matches the mass-zero leaf. -/
def gap (R : Renormalization tr) (D : Notes tr) {k : ℕ}
    (V : Fin k → Label) (f : Fin k → Test) (i N : ℕ) : ℂ :=
  D.R.corr i N V f - R.corr i N V f

theorem generators (h : MassComparison R (mean R) D.mean) {k : ℕ}
    (V : Fin k → Label) (hV : ∀ j, V j ∈ D.G) {f : Fin k → Test} (hf : Apart f) :
    Vanish (gap R D V f) := by
  classical
  let 𝓥 := Finset.univ.image V
  have h1 : ∀ j, V j ∈ 𝓥 := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hG : ∀ v ∈ 𝓥, v ∈ D.G := by
    intro v hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact hV j
  obtain ⟨ρ, ε, hε, hb, hd⟩ := margin hf
  obtain ⟨r, hr⟩ := h 𝓥 k ρ ε hG hε
  obtain ⟨g, c, he, hw⟩ := normalize h1 f hb hd r
  have small : Vanish (gap R D V g) := by
    filter_upwards [hr] with i hi
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hi _ (half_pos hδ)] with N hN
    specialize hN _ hw
    change ‖wordVal R (mean R) i N (BoundsSplit.word V g) -
      wordVal D.R (mean D.R) i N (BoundsSplit.word V g)‖ ≤ δ / 2 at hN
    rw [from_labels, from_labels, norm_sub_rev] at hN
    rw [dist_zero_right]
    exact hN.trans_lt (half_lt_self hδ)
  apply (small.const_mul (∏ j, c j)).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun N => by
    rw [he, gap, gap, corr_scale, corr_scale, mul_sub]

theorem all_labels (span : Submodule.span ℂ D.G = ⊤)
    (h : MassComparison R (mean R) D.mean) {k : ℕ} {f : Fin k → Test} (hf : Apart f) :
    ∀ V : Fin k → Label, Vanish (gap R D V f) := by
  classical
  refine multi_ind _ D.G span (fun V hV => generators h V hV hf) ?_ ?_ ?_
  · intro V a
    apply Vanish.of_zero
    intro i N
    have h0 : ∀ {t : Trajectory} (Q : Renormalization t), Q.corr i N (update V a 0) f = 0 := by
      intro t Q
      have := corr_smul_left Q i N V f a 0 0
      rwa [zero_mul, smul_zero] at this
    rw [gap, h0, h0, sub_self]
  · intro V a x y hx hy
    apply (hx.add hy).congr
    exact Eventually.of_forall fun i => Eventually.of_forall fun N => by
      simp only [gap, corr_add_left]
      ring
  · intro V a c x hx
    apply (hx.const_mul c).congr
    exact Eventually.of_forall fun i => Eventually.of_forall fun N => by
      simp only [gap, corr_smul_left, mul_sub]

theorem compare (span : Submodule.span ℂ D.G = ⊤) (hs : ScalarCentred D)
    (h : MassComparison R (tiedScalar R D) D) {k : ℕ}
    (V : Fin k → Label) {f : Fin k → Test} (hf : Apart f) :
    Vanish (gap R D V f) :=
  all_labels span ((centered_iff R hs).1 h) hf V

#print axioms MassLift.gap
#print axioms MassLift.generators
#print axioms MassLift.all_labels
#print axioms MassLift.compare

end MassLift
end
