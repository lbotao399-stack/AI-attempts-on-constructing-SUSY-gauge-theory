import ConeAction

/-! # A single weak first-order identity gives all five interior jets -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a : ℝ → Momentum → G} {q : ℝ → ℂ} {w u : Momentum}
    {T : G →L[ℂ] ℂ} {D : Set (G →L[ℂ] ℂ)}

variable {R₀ : Module.Dual ℂ G}

/-- A single scalar boundary value and a first-order action on fixed tests. -/
def cone_weak (a : ℝ → Momentum → G) (q : ℝ → ℂ)
    (w : Momentum) (R₀ : Module.Dual ℂ G) : Prop :=
  ∃ T : G →L[ℂ] ℂ, T.toLinearMap = R₀ ∧
    ∀ u ∈ ball (0:Momentum) 1, 0 < u 0 →
      (∃ D, T ∈ D ∧ cone_action a D w u) ∧
      ∀ᶠ t in atTop,
        Tendsto (fun s => T (a t (cone_direction w s u))) (𝓝[>] (0:ℝ)) (𝓝 (q t))

theorem cone_weak_jets (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (h : cone_weak a q w R₀) :
    cone_jets a q w R₀ := by
  obtain ⟨T,e,m⟩ := h
  intro u hu k
  obtain ⟨⟨D,hT,d⟩,p⟩ := m u hu k
  let B := {J // cone_words D J}
  have step (J : B) : ∃ K : B, ∀ᶠ t in atTop, ∀ s ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun x => J.val x (a t (cone_direction w x u)))
        (K.val s (a t (cone_direction w s u))) s := by
    obtain ⟨K,hK,q⟩ := cone_words_step hw h₀ k d J.property
    exact ⟨⟨K,hK⟩,q⟩
  choose nextStep r using step
  let J : ℕ → B := Nat.rec ⟨fun _ => T,cone_words_constant hT⟩ (fun _ j => nextStep j)
  refine ⟨fun n => (J n).val,fun n _ => cone_words_continuous (J n).property,e,?_⟩
  filter_upwards [p,r (J 0),r (J 1),r (J 2),r (J 3),r (J 4)] with t h a₀ a₁ a₂ a₃ a₄
  refine ⟨h,?_⟩
  intro s hs i hi
  interval_cases i
  · exact a₀ s hs
  · exact a₁ s hs
  · exact a₂ s hs
  · exact a₃ s hs
  · exact a₄ s hs

theorem cone_rotated_jets {ρ : Fin n → Momentum ≃ₗᵢ[ℝ] Momentum} {k : Fin n}
    (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (h : ∀ i u, ρ i u 0 = u 0) (e : ρ k w = w)
    (d : cone_weak (fun t => cone_orbit ρ (a t)) q w (R₀.comp (LinearMap.proj k))) :
    orbit_jets a q w R₀ :=
  ⟨n,ρ,k,h,e,cone_weak_jets hw h₀ d⟩

#print axioms XuGap.EnergyUnits.cone_weak_jets
#print axioms XuGap.EnergyUnits.cone_rotated_jets

end EnergyUnits
end XuGap
