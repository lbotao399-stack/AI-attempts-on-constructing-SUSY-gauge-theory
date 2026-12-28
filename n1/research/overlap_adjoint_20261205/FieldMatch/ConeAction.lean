import ConeVelocity

/-! # Repeated differentiation from a weak infinitesimal action -/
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

/-- Lie differentiation on the open cap sends each fixed test to another
fixed test. The latter can depend on the infinitesimal rotation. -/
def cone_action (a : ℝ → Momentum → G) (D : Set (G →L[ℂ] ℂ)) (w u : Momentum) : Prop :=
  ∀ T ∈ D, ∃ B ∈ D, ∀ᶠ t in atTop, ∀ v ∈ upper_cap, ∃ A : Momentum →L[ℝ] ℂ,
    HasFDerivAt (fun x => T (a t x)) A v ∧
    A (cone_generator w u v) = B (a t v)

theorem cone_action_read (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (hu : 0 < u 0)
    (h : cone_action a D w u) (hT : T ∈ D) :
    ∃ B ∈ D, ∀ᶠ t in atTop, ∀ s ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun x => T (a t (cone_direction w x u)))
        ((cone_speed w u s:ℂ) * B (a t (cone_direction w s u))) s := by
  obtain ⟨B,k,d⟩ := h T hT
  refine ⟨B,k,?_⟩
  filter_upwards [d] with t ht
  intro s hs
  obtain ⟨A,b,e⟩ := ht _ (cone_upper h₀ hu ⟨hs.1,hs.2.le⟩)
  have c := b.comp_hasDerivAt s (cone_velocity hw h₀ hu ⟨hs.1.le,hs.2.le⟩)
  rw [map_smul,e,Complex.real_smul] at c
  exact c

/-- Finite sums of tests with smooth scalar coefficients. -/
inductive cone_words (D : Set (G →L[ℂ] ℂ)) : (ℝ → G →L[ℂ] ℂ) → Prop
  | basic (T : G →L[ℂ] ℂ) (hT : T ∈ D) (r : ℝ → ℝ)
      (p : ∀ s ∈ Icc (0:ℝ) 1, ∀ n : ℕ, ContDiffAt ℝ n r s) :
      cone_words D (fun s => (r s:ℂ) • T)
  | add {J K} (h : cone_words D J) (g : cone_words D K) :
      cone_words D (fun s => J s + K s)

theorem cone_words_constant (hT : T ∈ D) : cone_words D (fun _ => T) := by
  simpa only [Complex.ofReal_one,one_smul] using
    (cone_words.basic T hT (fun _ => 1) (fun _ _ _ => contDiffAt_const))

theorem cone_words_continuous {J} (p : cone_words D J) :
    ContinuousOn J (Icc 0 1) := by
  induction p with
  | basic T hT r p =>
    intro s hs
    exact ((Complex.continuous_ofReal.continuousAt.comp (p s hs 1).continuousAt).smul
      continuousAt_const).continuousWithinAt
  | add _ _ i j => exact i.add j

theorem cone_deriv_smooth {r : ℝ → ℝ} {s : ℝ}
    (h : ∀ n : ℕ, ContDiffAt ℝ n r s) (m : ℕ) :
    ContDiffAt ℝ m (deriv r) s := by
  have g : ContDiffAt ℝ (↑m+1) r s := by simpa using h (m+1)
  exact (g.fderiv_right le_rfl).clm_apply (g := fun _ => (1:ℝ)) contDiffAt_const

theorem cone_words_step (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (hu : 0 < u 0)
    (h : cone_action a D w u) {J} (j : cone_words D J) :
    ∃ K, cone_words D K ∧ ∀ᶠ t in atTop, ∀ s ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun x => J x (a t (cone_direction w x u)))
        (K s (a t (cone_direction w s u))) s := by
  induction j with
  | basic T hT r p =>
    obtain ⟨B,hB,k⟩ := cone_action_read hw h₀ hu h hT
    refine ⟨_,(cone_words.basic T hT (deriv r) (fun s hs => cone_deriv_smooth (p s hs))).add
      (cone_words.basic B hB (fun s => r s * cone_speed w u s)
        (fun s hs n => (p s hs n).mul (cone_speed_smooth hw h₀ hu hs n))),?_⟩
    filter_upwards [k] with t ht
    intro s hs
    have b := ((p s ⟨hs.1.le,hs.2.le⟩ 1).differentiableAt (by simp)).hasDerivAt.ofReal_comp
    simpa only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      smul_eq_mul,Complex.ofReal_mul,mul_assoc] using b.mul (ht s hs)
  | add _ _ i j =>
    obtain ⟨J,hJ,p⟩ := i
    obtain ⟨K,hK,q⟩ := j
    refine ⟨_,hJ.add hK,?_⟩
    filter_upwards [p,q] with t hp hq
    exact fun s hs => (hp s hs).add (hq s hs)

#print axioms XuGap.EnergyUnits.cone_action_read
#print axioms XuGap.EnergyUnits.cone_words_constant
#print axioms XuGap.EnergyUnits.cone_words_continuous
#print axioms XuGap.EnergyUnits.cone_deriv_smooth
#print axioms XuGap.EnergyUnits.cone_words_step

end EnergyUnits
end XuGap
