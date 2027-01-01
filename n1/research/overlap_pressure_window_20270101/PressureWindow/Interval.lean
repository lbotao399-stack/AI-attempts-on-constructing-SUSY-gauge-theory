import PressureWindow.Window
import SelectedVacua.Final

/-! One prescribed massless family or a realization on every allowed residual template. The original hypotheses make no measurable-choice demand on the maps indexed by the coupling. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace PressureWindow

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy SelectedVacua
variable {t v : Trajectory} {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}

open VacuumShare
variable {F : CouplingFamily} {C : ℝ} {Q : ℕ → ℝ → Prop} {zero : Bool}

def RealInterval (F : CouplingFamily) (C : ℝ) (Q : ℕ → ℝ → Prop) (zero : Bool) : Prop :=
  (∀ᵐ x ∂volume.restrict (window F C), (∀ n, Q n x) ∧ Carries (F.tr x) zero) ∧
  (zero = true → ∀ᵐ x ∂volume.restrict (window F C), OnAxes (massless (F.tr x))) ∧
  (zero = false → ∀ w : ℝ → Trajectory, (∀ x, massless (w x) = massless (F.tr x)) →
    ∀ b : ℝ → ℕ → ℕ, ∃ G : CouplingFamily, G.lo = F.lo+C ∧ G.hi = F.lo+4*C-C ∧
      (∀ x, massless (G.tr x) = massless (F.tr x)) ∧
      ∀ᵐ x ∂volume.restrict G.I, Realizes (w x) (G.tr x) (b x))

theorem interval (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (r : RangeAt F C Q zero (2*C)) : RealInterval F C Q zero := by
  rw [← window_volume F hc] at r
  have a := almost r
  refine ⟨a,fun e => a.mono fun x hx => ?_,fun e => ?_⟩
  · exact (e ▸ hx.2 : Carries (F.tr x) true).axes
  exact extend_family hc width (a.mono fun x h => e ▸ h.2)

theorem to_final (G : CouplingFamily) (w : ℝ → Trajectory) (b : ℝ → ℕ → ℕ)
    (h : ∀ᵐ x ∂volume.restrict G.I, Realizes (w x) (G.tr x) (b x)) : LatticeGap.FinalAE := by
  refine ⟨G,?_⟩
  filter_upwards [h] with x e
  obtain ⟨p,c,hp,hc,_,_,R,w,ξ,z⟩ := e
  exact ⟨p,c,hp,hc,R,w,z.1,z.good.mono fun _ a => a.1⟩

theorem RealInterval.finalAE (h : RealInterval F C Q zero)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) : LatticeGap.FinalAE := by
  cases zero with
  | false =>
    obtain ⟨G,_,_,_,r⟩ := h.2.2 rfl F.tr (fun _ => rfl) (fun _ _ => 0)
    exact to_final G _ _ r
  | true =>
    let G := exact_family F hc width
    exact to_final G G.tr (fun _ _ => 0) ((h.2.1 rfl).mono fun _ a => prescribed a _)

end PressureWindow

#print axioms PressureWindow.interval
#print axioms PressureWindow.to_final
#print axioms PressureWindow.RealInterval.finalAE
