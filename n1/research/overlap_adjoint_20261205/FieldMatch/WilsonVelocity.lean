import WilsonEight

/-!
# The odd and even radial velocities with the original half-distance weight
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

open Displace.Terms

variable {X Y : ℝ → ℝ → H →L[ℂ] H}

theorem wilson_difference (h : wilsonData P q p X) (k : wilsonData P q p Y) :
    wilsonData P q p (fun t d => X t d - Y t d) := by
  refine ⟨?_,fun d hd => (h.2.1 d hd).sub (k.2.1 d hd),
    fun t ht => heat_subtract (h.2.2 t ht) (k.2.2 t ht)⟩
  simpa only [neg_one_smul,sub_eq_add_neg] using wilson_combine h.1 k.1 (-1)

theorem wilson_add (h : wilsonData P q p X) (k : wilsonData P q p Y) :
    wilsonData P q p (fun t d => X t d + Y t d) := by
  refine ⟨?_,fun d hd => (h.2.1 d hd).add (k.2.1 d hd),fun t ht => ?_⟩
  · simpa only [one_smul] using wilson_combine h.1 k.1 1
  simpa only [one_smul] using heat_combine (h.2.2 t ht) (k.2.2 t ht) 1

theorem wilson_velocity (h : wilsonData P q p X) :
    wilsonData P q p (fun t d => halfDistance (-t) • X t d) := by
  refine ⟨wilson_bound h.1 ?_,?_,?_⟩
  · intro t ht K _
    have h₀ : 0 ≤ halfDistance (-t) := by unfold halfDistance; positivity
    have h₁ : halfDistance (-t) ≤ 1 := by
      unfold halfDistance
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
    rw [norm_smul,Real.norm_of_nonneg h₀]
    exact mul_le_of_le_one_left (norm_nonneg _) h₁
  · intro d hd
    have c : Continuous (fun t : ℝ => halfDistance (-t)) := by unfold halfDistance; fun_prop
    exact c.aestronglyMeasurable.smul (h.2.1 d hd)
  intro t ht
  have a := h.2.2 t ht
  simpa only [sub_self,zero_add,Complex.coe_smul] using
    heat_combine (heat_subtract a a) a (halfDistance (-t) : ℂ)

theorem wilson_inward (loc : P.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents P ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (he : P.parity (ℓ 2) = true) (hb : P.parity (ℓ 3) = false) :
    wilsonData P q true (fun t d => inwardN x d t) ∧
    wilsonData P q false (fun t d => inwardM x d t) := by
  have h := wilson_eight loc hw hu hx hs ha he hb
  exact ⟨wilson_velocity (wilson_difference (h 6) (h 7)),
    wilson_velocity (wilson_add (wilson_difference (h 0) (h 1))
      (wilson_add (h 2) (h 3)))⟩

#print axioms XuGap.EnergyUnits.wilson_difference
#print axioms XuGap.EnergyUnits.wilson_add
#print axioms XuGap.EnergyUnits.wilson_velocity
#print axioms XuGap.EnergyUnits.wilson_inward

end EnergyUnits
end XuGap
