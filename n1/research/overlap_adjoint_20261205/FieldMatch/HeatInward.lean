import HeatSites
import LocalBounds.RestoreSlots
import LocalBounds.InwardWords

/-!
# Both ordered products with the scalar vacuum terms restored
-/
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

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

open UniformGradient
variable {w : Momentum} {z : Z} {v : ℂ} {ℓ : Fin 4 → Λ}
    {x : ℕ → ℝ → physicalSite q z w}

theorem heat_slot (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents P ℓ v x) (ha : P.parity (ℓ 1) = true)
    {r : ℝ} (hr : 0 < r) (i : Fin 8) (hi : i = 4 ∨ i = 5) :
    ∃ V : ℝ → H →L[ℂ] H, heatField P q true (r/2) V ∧
      ∀ e, 0 < e → Tendsto
        (fun j => correctionSlot (cutAt s e) (x j (r/2)) (x j (-(r/2))) i) atTop (𝓝 (V e)) := by
  have a (b : Bool) := heat_site P q (ℓ 1) (heat_position hw hu hr b)
  simp only [ha] at a
  rcases hi with rfl|rfl
  · refine ⟨_,a false,fun e he => ?_⟩
    refine (site_cut_limit g q.positive (P.point (ℓ 1)) he (sitePosition w r false)).congr
      fun j => ?_
    exact congrArg (cutAt s e) (first_component P ℓ hx 4 j r).symm
  refine ⟨_,a true,fun e he => ?_⟩
  refine (site_cut_limit g q.positive (P.point (ℓ 1)) he (sitePosition w r true)).congr
    fun j => ?_
  exact congrArg (cutAt s e) (second_component P ℓ hx 5 j r).symm

theorem heat_restored (loc : P.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents P ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (t : ℝ) (i : Fin 8) (hi : i = 4 ∨ i = 5) :
    heatField P q true (Real.exp (-t)/2) (fun e => inwardWord x e i t) := by
  let r := Real.exp (-t)
  have hr := Real.exp_pos (-t)
  obtain ⟨X,hX,lX⟩ := heat_ordered loc hw hu hr (ℓ (siteTag i false)) (ℓ (siteTag i true))
  have par : xor (P.parity (ℓ (siteTag i false))) (P.parity (ℓ (siteTag i true))) = true := by
    rcases hi with rfl|rfl
    · change xor (P.parity (ℓ 1)) (P.parity (ℓ 0)) = true
      rw [ha,hs]; rfl
    change xor (P.parity (ℓ 0)) (P.parity (ℓ 1)) = true
    rw [ha,hs]; rfl
  rw [par] at hX
  obtain ⟨Y,hY,lY⟩ := heat_slot hw hu hx ha hr i hi
  obtain ⟨A,k,b⟩ := heat_combine hX hY v
  refine ⟨A,fun e he => ?_,b⟩
  have l : Tendsto (siteBlock 0 x x e i r) atTop (𝓝 (X e + v • Y e)) := by
    refine ((lX e he).add ((lY e he).const_smul v)).congr fun j => ?_
    have h := restore_slots (cutAt s e) (x j (r/2)) (x j (-(r/2))) v i
    change cutAt s e (siteWord 0 x x i r j) =
      cutAt s e (firstSite v (x j (r/2)) i * secondSite v (x j (-(r/2))) i) + _ at h
    rw [first_component P ℓ hx,second_component P ℓ hx] at h
    exact h.symm
  exact l.limUnder_eq.trans (k _ he)

theorem heat_inward (loc : P.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents P ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true) (t : ℝ) :
    heatField P q true ((1/2) * Real.exp (-t)) (fun e => inwardU x e t) := by
  rw [one_div,inv_mul_eq_div]
  simpa only [one_smul,inwardU] using heat_combine (heat_restored loc hw hu hx hs ha t 4 (.inl rfl))
    (heat_restored loc hw hu hx hs ha t 5 (.inr rfl)) 1

#print axioms XuGap.EnergyUnits.heat_slot
#print axioms XuGap.EnergyUnits.heat_restored
#print axioms XuGap.EnergyUnits.heat_inward

end EnergyUnits
end XuGap
