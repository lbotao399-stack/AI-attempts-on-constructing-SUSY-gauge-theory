import SeaTranslations.MirrorWilson
import SeaTranslations.SpinSlot
import SeaTranslations.Colours

/-! Use only transverse reflections so that even the phase of the forward reading is compared at fixed direction. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

theorem mirror_slot {n : ℕ} [NeZero n] (μ : Fin 4) (x : Site n) (l : Fin 4) (a : Fin 3) :
    At (mirror μ) (x,l,a) (reverseSite μ x,otherSpin μ l,a) :=
  compose_at (spin_row x μ l a) (sites_slot (reversePerm μ) x (otherSpin μ l) a)

variable (x : Site s.reference.geometry.n) (i l : Fin 4)
include hs

theorem price_spin (a : Fin 3) :
    budget s (readRow s (x,l,a)) = budget s (readRow s (x,0,a)) := by
  apply two_flips (fun k => budget s (readRow s (x,k,a))) 0 _ l
  intro μ _ k
  exact (budget_exchange hs (reflection μ) (mirror_slot μ x k a)).trans
    (price_at_site hs _ x _ _)

theorem singlet_spin :
    singlet s x i l = singlet s x i 0 := by
  apply two_flips (fun k => singlet s x i k) i _ l
  intro μ e k
  have h := diag_exchange hs (reflection μ) (fun U => forward U i) (fun U => forward U i)
    (mirror_slot μ x k 0) (fun U => mirror_forward U e.symm)
  rw [read_singlet hs,read_singlet hs,singlet_at_site hs (reverseSite μ x) x] at h
  exact neg_injective h

theorem fixed_price (j : Slot s.reference.geometry.n) :
    s.mass * gain s.reference.geometry.n ≤ budget s (readRow s j) := by
  obtain ⟨k,h⟩ := choose_site_and_colour hs
  rcases j with ⟨y,t,a⟩
  rw [price_spin hs y t a,← price_spin hs y k a]
  exact h y a

#print axioms XuGap.SeaTranslations.mirror_slot
#print axioms XuGap.SeaTranslations.price_spin
#print axioms XuGap.SeaTranslations.singlet_spin
#print axioms XuGap.SeaTranslations.fixed_price

end XuGap.SeaTranslations
