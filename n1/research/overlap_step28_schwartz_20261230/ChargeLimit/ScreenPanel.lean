import ChargeLimit.ScreenClip
import ChargeLimit.ScreenGram
import ChargeLimit.IntrinsicEstimator

/-! A finite sum of original signed correlations in a single patch per permitted order. All other orders are identically zero. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested)
open Intrinsic (estimator finite finite_limit accessible accessible_eq accessible_momentum)
variable {A : ∀ k, Patch k}

open FourierTransform Tubes
open scoped FourierTransform

lemma accessible_word (b : Word) (P : Patch b.length) :
    (fun D : Data => D.moment b) ∈ accessible P := by
  let l := fun i => (b.get i).1
  let f := fun i => (b.get i).2
  apply accessible_eq (accessible_momentum P l (𝓕⁻ (productTest f)))
  intro D hd
  simpa only [l,f,tuple,Prod.mk.eta,List.ofFn_get] using
    ((envelope_iff.mp hd l).moment f).symm

open Classical in
def panel (A : ∀ k, Patch k) (L : Regulators) (s : Stage) (b : Word) : ℂ :=
  if allows b.length then finite (accessible_word b (A b.length)) L s else 0

theorem panel_limit (A : ∀ k, Patch k) (hb : BoundedLimit L) :
    Wordwise nested (panel A L) (clip L.table.moment) := by
  intro b
  have hd : Envelope L.table := envelope_of_spectral hb.regular hb.tests.1
  by_cases h : allows b.length
  · simp only [panel,clip,if_pos h]
    exact finite_limit (accessible_word b (A b.length)) hb.converges hd
  simp only [panel,clip,if_neg h]
  exact tendsto_const_nhds

theorem panel_local {C : ∀ k, Patch k}
    (h : ∀ k, allows k → A k = C k) : panel A L = panel C L := by
  classical
  funext s b
  unfold panel
  by_cases hb : allows b.length
  · exact congrArg (fun p => if allows b.length then finite (accessible_word b p) L s else 0)
      (h _ hb)
  simp only [if_neg hb]

end ChargeLimit.Screen
