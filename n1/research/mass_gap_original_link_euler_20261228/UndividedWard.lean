import XuGap.FermiShift
import XuGap.EndpointContact

/-!
# The finite undivided gQ Ward identity

All original sites, spin components, colours and ordered tails are
retained. The negative exponent response is the full action insertion
in this normalization, including the collar and the nonlocal cubic term.
No exact SUSY of that action is asserted.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualMicroscopicRowsU01
variable (r : ActualU1FiniteRegulator) (ξ : Site r.geometry.n → Fin 4 → ℂ) (g : ℝ)
    {k : ℕ} (b : r.gaugeConfig → ℂ) (u : r.gaugeConfig → r.slots → ℂ)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)

def wardContact (V : r.gaugeConfig) : ℂ :=
  susyShiftContact r ξ b u B V + ∑ l, ∑ a, transportContact r ξ g b u B l a V

def wardAction (V : r.gaugeConfig) : ℂ :=
  -(susyShiftExponent r ξ b u B V + ∑ l, ∑ a, transportExponent r ξ g b u B l a V)

def WardRegular (r : ActualU1FiniteRegulator) {k : ℕ}
    (b : r.gaugeConfig → ℂ) (u : r.gaugeConfig → r.slots → ℂ)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) : Prop :=
  ∀ l a, LinkC1 l a b ∧ LinkRow r l a u ∧ LinkRows r l a B

def undividedWard : Prop :=
  0 < (actualU1VacuumDenominator r).re ∧ (actualU1VacuumDenominator r).im = 0 ∧
    Integrable (wardContact r ξ g b u B) (linkMeasure r.geometry.n) ∧
    Integrable (wardAction r ξ g b u B) (linkMeasure r.geometry.n) ∧
    linkAverage r (wardContact r ξ g b u B) = linkAverage r (wardAction r ξ g b u B)

variable {r b u B}

theorem ward_functions_continuous (h : WardRegular r b u B) :
    Continuous (wardContact r ξ g b u B) ∧ Continuous (wardAction r ξ g b u B) := by
  have ht (l : Link r.geometry.n) (a : Fin 3) :=
    transport_continuous ξ g (h l a).1 (h l a).2.1 (h l a).2.2
  obtain ⟨h₁,h₂,h₃⟩ := h (0,0) 0
  exact ⟨(shift_contact_continuous ξ h₁ h₂ h₃).add
    (continuous_finset_sum _ fun l _ => continuous_finset_sum _ fun a _ => (ht l a).1),
    ((shift_exponent_continuous ξ h₁ h₂ h₃).add
      (continuous_finset_sum _ fun l _ => continuous_finset_sum _ fun a _ => (ht l a).2)).neg⟩

theorem ward_formula (h : WardRegular r b u B) :
    undividedWard r ξ g b u B := by
  obtain ⟨hc,ha⟩ := ward_functions_continuous ξ g h
  obtain ⟨hp,hr⟩ := actualU1_partition_pos r
  refine ⟨hp,hr,link_cont_integrable hc,link_cont_integrable ha,?_⟩
  have ht (l : Link r.geometry.n) (a : Fin 3) :=
    transport_continuous ξ g (h l a).1 (h l a).2.1 (h l a).2.2
  have hi (l : Link r.geometry.n) (a : Fin 3) :
      Integrable (fun V => transportContact r ξ g b u B l a V +
        transportExponent r ξ g b u B l a V) (linkMeasure r.geometry.n) :=
    link_cont_integrable ((ht l a).1.add (ht l a).2)
  let F (l : Link r.geometry.n) (a : Fin 3) (V : r.gaugeConfig) :=
    transportContact r ξ g b u B l a V + transportExponent r ξ g b u B l a V
  have he : (fun V => wardContact r ξ g b u B V - wardAction r ξ g b u B V) =
      fun V => ∑ l, ∑ a, F l a V := by
    funext V
    unfold wardContact wardAction F
    rw [sub_neg_eq_add,add_add_add_comm,shift_pointwise_zero,zero_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib.symm
  apply congrArg (fun z => z / actualU1VacuumDenominator r)
  apply sub_eq_zero.mp
  rw [← integral_sub (link_cont_integrable hc) (link_cont_integrable ha),he,
    integral_finset_sum _ (fun l _ => integrable_finset_sum _ (fun a _ => hi l a))]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_finset_sum _ (fun a _ => hi l a)]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_add (link_cont_integrable (ht l a).1) (link_cont_integrable (ht l a).2)]
  exact transport_cancel ξ g (h l a).1 (h l a).2.1 (h l a).2.2

end XuGap

#print axioms XuGap.ward_functions_continuous
#print axioms XuGap.ward_formula
