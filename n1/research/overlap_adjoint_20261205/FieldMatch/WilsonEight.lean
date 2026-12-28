import WilsonSlots
import LocalBounds.InwardRays
import LocalBounds.LineOrbit

/-!
# Polynomial growth, measurability and local heat representation for all eight words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

open UniformGradient
variable {w : Momentum} {z : Z} {v : ℂ} {ℓ : Fin 4 → Λ}
    {x : ℕ → ℝ → physicalSite q z w}

def wilsonData (P : PointFamily m Λ) (q : Charges g P.grade) (p : Bool)
    (X : ℝ → ℝ → H →L[ℂ] H) : Prop :=
  wilsonGrowth X ∧ wilsonMeasurable X ∧
  ∀ t, 0 ≤ t → heatField P q p ((1/2) * Real.exp (-t)) (X t)

theorem wilson_eight (loc : P.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents P ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (he : P.parity (ℓ 2) = true) (hb : P.parity (ℓ 3) = false) (i : Fin 8) :
    wilsonData P q (wilsonParity i) (fun t e => inwardWord x e i t) := by
  choose X hX lX using fun t : ℝ => heat_ordered (q := q) loc hw hu (Real.exp_pos (-t))
    (ℓ (siteTag i false)) (ℓ (siteTag i true))
  rw [wilson_tags hs ha he hb] at hX
  obtain ⟨Y,pY,hY,lY⟩ := wilson_correction hw hu hx hs ha he hb i
  have pX := wilson_ordered (q := q) (X := X) loc hw hu
    (ℓ (siteTag i false)) (ℓ (siteTag i true))
    (fun t e h => lX t e (zero_lt_one.trans_le h))
  have lim (t e : ℝ) (h : 0 < e) :
      Tendsto (siteBlock 0 x x e i (Real.exp (-t))) atTop (𝓝 (X t e + v • Y t e)) := by
    refine ((lX t e h).add ((lY t e h).const_smul v)).congr fun j => ?_
    let r := Real.exp (-t)
    have k := restore_slots (cutAt s e) (x j (r/2)) (x j (-(r/2))) v i
    change cutAt s e (siteWord 0 x x i r j) =
      cutAt s e (firstSite v (x j (r/2)) i * secondSite v (x j (-(r/2))) i) + _ at k
    rw [first_component P ℓ hx,second_component P ℓ hx] at k
    exact k.symm
  refine ⟨wilson_bound (wilson_combine pX pY v) ?_,?_,?_⟩
  · intro t _ K hk
    simp only [inwardWord,(lim t K (zero_lt_one.trans_le hk)).limUnder_eq,le_refl]
  · intro e h
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun j t => siteBlock 0 x x e i (Real.exp (-t)) j) (fun j => ?_) ?_
    · have weak := fun j => full_orbit (component_weak g hx j)
      exact ((smooth_words h weak weak i j).comp continuous_neg).aestronglyMeasurable
    exact Eventually.of_forall fun t => cauchy_lim (lim t e h).cauchySeq
  intro t _
  rw [one_div,inv_mul_eq_div]
  obtain ⟨A,k,b⟩ := heat_combine (hX t) (hY t) v
  exact ⟨A,fun e h => (lim t e h).limUnder_eq.trans (k e h),b⟩

#print axioms XuGap.EnergyUnits.wilson_eight

end EnergyUnits
end XuGap
