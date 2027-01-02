import TargetThinRank.Centered

/-! Criterion for a further measurement using unnormalized, ordered integrals. Its scalar may vary with the cutoff and the vector. -/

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

def priced (l : Filter Ω) (c : SU2 → ℝ) (β' : Ω → ℝ) (Y : Ω → Submodule ℂ E)
    (D : ∀ k, E →ₗ[ℂ] Observable (r k)) (O : ∀ k, Observable (r k)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k in l, ∀ x ∈ Y k, ‖x‖ = 1 →
    let I := @latticeIntegral (r k) (β' k) c
    let v := δ * ‖vacuum (r k) (β' k) c‖
    ∃ (s : ℂ) (R G : Observable (r k)), Tame R ∧ Tame G ∧ I R = 0 ∧
      D k x = R - G - s • (1 : Observable (r k)) ∧
      ‖I (R * O k)‖ + ‖I (G * O k)‖ ≤ v ∧ ‖I G‖ ≤ v

theorem attach [FiniteDimensional ℂ E] [l.NeBot]
    (t : ∀ i, Tendsto (fun k => A k i) l (𝓝 (F i))) (u : fits l A Y)
    (rank : ∀ᶠ k in l, Module.finrank ℂ (common F) ≤ Module.finrank ℂ (Y k))
    (hc : IsCutoff c) (a : ∀ k x, Tame (D k x)) (o : ∀ k, Tame (O k))
    {z : ℂ} (s : Tendsto (fun k => datum (β' k) c (O k)) l (𝓝 z))
    (v : ∀ j, Tendsto (fun k => pair (β' k) c (D k (b j)) (O k)) l (𝓝 (Z₀ (b j))))
    (h : priced l c β' Y D O) :
    ∀ x ∈ common F, Z₀ x = 0 := by
  apply no_more t (centered_limit hc a o β' v) u rank
  apply centered_small hc a o β' s
  intro δ d
  filter_upwards [h δ d] with k r x hx nx
  obtain ⟨_,_,_,m,n,l,e,p,j⟩ := r x hx nx
  exact magnitude hc m n (o k) l e p j

end
end TargetThinRank

#print axioms TargetThinRank.priced
#print axioms TargetThinRank.attach
