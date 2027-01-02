import TargetThinRank.Unpack
import TargetThinRank.Components
import TargetThinRank.Unit

/-! The mixed limit is needed on a fixed basis only. Coincident spectator labels require their own limit. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {Ω : Type} {l : Filter Ω} {A : Ω → I → E →L[ℂ] ℂ}

variable {r : Ω → ℕ+} {c : SU2 → ℝ} {β' : Ω → ℝ}
    {D : ∀ k, E →ₗ[ℂ] Observable (r k)} {O : ∀ k, Observable (r k)}
    {Z₀ : E →L[ℂ] ℂ} {Y : Ω → Submodule ℂ E}
    {J₀ : Type} [Fintype J₀] {b : Module.Basis J₀ ℂ E}

variable [FiniteDimensional ℂ E]

theorem centered_limit (hc : IsCutoff c) (a : ∀ k x, Tame (D k x)) (o : ∀ k, Tame (O k))
    (β' : Ω → ℝ) (t : ∀ j, Tendsto (fun k => pair (β' k) c (D k (b j)) (O k))
      l (𝓝 (Z₀ (b j)))) :
    Tendsto (fun k => extra hc (β' k) (a k) (o k)) l (𝓝 Z₀) :=
  component_limit (b := b) t

theorem centered_small (hc : IsCutoff c) (a : ∀ k x, Tame (D k x)) (o : ∀ k, Tame (O k))
    (β' : Ω → ℝ) {z : ℂ}
    (limit : Tendsto (fun k => datum (β' k) c (O k)) l (𝓝 z))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in l, ∀ x ∈ Y k, ‖x‖ = 1 →
      ‖pair (β' k) c (D k x) (O k)‖ ≤ δ * (1 + ‖datum (β' k) c (O k)‖)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, ∀ x ∈ Y k, ‖extra hc (β' k) (a k) (o k) x‖ ≤ ε * ‖x‖ := by
  intro ε he
  have u : 0 < ε / (2 + ‖z‖) := by positivity
  have j := limit.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))
  filter_upwards [j,h _ u] with k p w x hx
  refine scale_unit (F := fun _ : Unit => extra hc (β' k) (a k) (o k))
    (s := {()}) ?_ x hx () (Finset.mem_singleton_self ())
  intro v hv nv i _
  exact (w v hv nv).trans ((mul_le_mul_of_nonneg_left
    (by linarith only [show ‖datum (β' k) c (O k)‖ < ‖z‖ + 1 from p] :
      1 + ‖datum (β' k) c (O k)‖ ≤ 2 + ‖z‖) u.le).trans_eq
        (div_mul_cancel₀ ε (by positivity)))

end
end TargetThinRank

#print axioms TargetThinRank.centered_limit
#print axioms TargetThinRank.centered_small
