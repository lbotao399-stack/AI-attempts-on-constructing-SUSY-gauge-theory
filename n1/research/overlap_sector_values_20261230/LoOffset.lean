import LoVertical
import LoRealUniqueness

/-!
# Reflection at two nearby real displacements
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzReflect
variable {T : Theory} {V : ℂ → T.H} {v : T.H} {G : ℝ → T.H} {r δ t : ℝ}

theorem offset (d : DifferentiableOn ℂ V (Metric.ball 0 r))
    (e : ∀ s : ℝ, |s| < r → ∀ x : ℝ, |x| < δ → |x+s| < δ →
      ⟪G x,V s⟫_ℂ = ⟪G (x+s),v⟫_ℂ) (ht : |t| < δ)
    {b : ℝ} (p : 0 < b) (q : b ≤ r/2) (k : b ≤ (δ-|t|)/2)
    {s : ℝ} (hs : |s| < b) :
    ∀ z : ℂ, ‖z‖ < b → ⟪G (t+s),V z⟫_ℂ = ⟪G t,V (z+s)⟫_ℂ := by
  have fit : MapsTo (fun z : ℂ => z + s) (Metric.ball 0 b) (Metric.ball 0 r) := by
    intro z hz
    rw [Metric.mem_ball,dist_zero_right] at hz ⊢
    exact within (hz.trans_le q) (by simpa using hs.trans_le q)
  have h : DifferentiableOn ℂ (fun z => ⟪G (t+s),V z⟫_ℂ) (Metric.ball 0 b) :=
    (innerSL ℂ (G (t+s))).differentiable.comp_differentiableOn
      (d.mono (Metric.ball_subset_ball (by linarith)))
  have j : DifferentiableOn ℂ (fun z => ⟪G t,V (z+s)⟫_ℂ) (Metric.ball 0 b) :=
    (innerSL ℂ (G t)).differentiable.comp_differentiableOn
      (d.comp (differentiableOn_id.add (differentiableOn_const _)) fit)
  intro z hz
  refine LorentzReflect.uniqueness p h j ?_ (show z ∈ Metric.ball 0 b by
    rwa [Metric.mem_ball,dist_zero_right])
  intro x hx
  have ht' : |t+s| < δ := (abs_add_le t s).trans_lt (by linarith)
  have hx' : |x+s| < r := (abs_add_le x s).trans_lt (by linarith)
  have h' : |t+s+x| < δ :=
    (abs_add_le (t+s) x).trans_lt (by linarith [abs_add_le t s])
  rw [← Complex.ofReal_add,e _ (by linarith : |x| < r) _ ht' h',e _ hx' _ ht
    (by rw [← add_assoc,add_right_comm];exact h'),← add_assoc,add_right_comm t x s]

#print axioms LorentzReflect.offset
end LorentzReflect
