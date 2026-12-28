import WilsonPrice
import HeatInward

/-!
# Restore each of the eight terms on the two inward rays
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

def wilsonParity : Fin 8 → Bool :=
  ![false,false,false,false,true,true,true,true]

theorem wilson_tags (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (he : P.parity (ℓ 2) = true) (hb : P.parity (ℓ 3) = false)
    (i : Fin 8) :
    xor (P.parity (ℓ (siteTag i false))) (P.parity (ℓ (siteTag i true))) = wilsonParity i := by
  fin_cases i <;> simp [siteTag,wilsonParity,hs,ha,he,hb]

theorem wilson_correction (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents P ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (he : P.parity (ℓ 2) = true) (hb : P.parity (ℓ 3) = false) (i : Fin 8) :
    ∃ Y : ℝ → ℝ → H →L[ℂ] H, wilsonGrowth Y ∧
      (∀ t, heatField P q (wilsonParity i) (Real.exp (-t)/2) (Y t)) ∧
      ∀ t e : ℝ, 0 < e → Tendsto
        (fun j => correctionSlot (cutAt s e) (x j (Real.exp (-t)/2)) (x j (-(Real.exp (-t)/2))) i)
        atTop (𝓝 (Y t e)) := by
  have single (k : Fin 4) (b : Bool) (hp : P.parity (ℓ k) = wilsonParity i)
      (eq : ∀ e j r, correctionSlot (cutAt s e) (x j (r/2)) (x j (-(r/2))) i =
        cutAt s e (siteRead g q.positive (P.point (ℓ k)) j (sitePosition w r b))) :
      ∃ Y : ℝ → ℝ → H →L[ℂ] H, wilsonGrowth Y ∧
        (∀ t, heatField P q (wilsonParity i) (Real.exp (-t)/2) (Y t)) ∧
        ∀ t e : ℝ, 0 < e → Tendsto
          (fun j => correctionSlot (cutAt s e) (x j (Real.exp (-t)/2)) (x j (-(Real.exp (-t)/2))) i)
          atTop (𝓝 (Y t e)) := by
    have a (t : ℝ) := heat_site P q (ℓ k) (heat_position hw hu (Real.exp_pos (-t)) b)
    rw [hp] at a
    refine ⟨_,?_,a,fun t e h => ?_⟩
    · refine wilson_point (P.point (ℓ k)) ?_
      intro t K hk
      have h := zero_lt_one.trans_le hk
      apply le_of_tendsto (site_cut_limit g q.positive (P.point (ℓ k)) h
        (sitePosition w (Real.exp (-t)) b)).norm
      exact Eventually.of_forall fun j => site_single_bound g q.positive (P.point (ℓ k)) h _ j
    exact (site_cut_limit g q.positive (P.point (ℓ k)) h
      (sitePosition w (Real.exp (-t)) b)).congr fun j => (eq e j _).symm
  have empty (hp : wilsonParity i = false)
      (eq : ∀ e j r, correctionSlot (cutAt s e) (x j (r/2)) (x j (-(r/2))) i = 0) :
      ∃ Y : ℝ → ℝ → H →L[ℂ] H, wilsonGrowth Y ∧
        (∀ t, heatField P q (wilsonParity i) (Real.exp (-t)/2) (Y t)) ∧
        ∀ t e : ℝ, 0 < e → Tendsto
          (fun j => correctionSlot (cutAt s e) (x j (Real.exp (-t)/2)) (x j (-(Real.exp (-t)/2))) i)
          atTop (𝓝 (Y t e)) := by
    refine ⟨fun _ _ => 0,wilson_point (P.point (ℓ 0)) (by simp),?_,fun t e _ => ?_⟩
    · intro t
      have h := heat_site P q (ℓ 0) (heat_position hw hu (Real.exp_pos (-t)) false)
      simpa only [hp,hs,sub_self] using heat_subtract h h
    exact tendsto_const_nhds.congr fun j => (eq e j _).symm
  fin_cases i
  · exact single 3 false hb fun e j r =>
      congrArg (cutAt s e) (first_component P ℓ hx 0 j r)
  · exact single 3 true hb fun e j r =>
      congrArg (cutAt s e) (second_component P ℓ hx 1 j r)
  · exact empty rfl fun _ _ _ => rfl
  · exact empty rfl fun _ _ _ => rfl
  · exact single 1 false ha fun e j r =>
      congrArg (cutAt s e) (first_component P ℓ hx 4 j r)
  · exact single 1 true ha fun e j r =>
      congrArg (cutAt s e) (second_component P ℓ hx 5 j r)
  · exact single 2 false he fun e j r =>
      congrArg (cutAt s e) (first_component P ℓ hx 6 j r)
  · exact single 2 true he fun e j r =>
      congrArg (cutAt s e) (second_component P ℓ hx 7 j r)

#print axioms XuGap.EnergyUnits.wilson_tags
#print axioms XuGap.EnergyUnits.wilson_correction

end EnergyUnits
end XuGap
