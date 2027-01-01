import PressureWindow.Retain
import PressureWindow.Union

/-! Restrict the coupling window and check the original two-sided bare coupling constants for every lattice. Mass extensions need no regularity in the coupling variable. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace PressureWindow

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy SelectedVacua
variable {t v : Trajectory} {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}

open VacuumShare
variable {F : CouplingFamily} {C : ℝ}

def windowFamily (F : CouplingFamily) {C : ℝ} (hc : 0 < C)
    (width : F.lo+4*C ≤ F.hi) (w : ℝ → Trajectory)
    (e : ∀ x, massless (w x) = massless (F.tr x)) : CouplingFamily where
  lo := F.lo+C
  hi := F.lo+4*C-C
  lt := by linarith
  tr := w
  a_common := by
    have same (x) : (w x).a = (F.tr x).a := by
      have z := congrArg Trajectory.a (e x)
      exact z
    exact fun x y => (same x).trans ((F.a_common x y).trans (same y).symm)
  side_common := by
    have same (x) : (w x).side = (F.tr x).side := by
      have z := congrArg Trajectory.side (e x)
      exact z
    exact fun x y => (same x).trans ((F.side_common x y).trans (same y).symm)
  rate := by
    have same (x) : (w x).β = (F.tr x).β := by
      have z := congrArg Trajectory.β (e x)
      exact z
    obtain ⟨c,p,M,h⟩ := F.rate
    refine ⟨c,p,M,fun i N x hx y hy u => ?_⟩
    rw [same x,same y]
    exact h i N x (window_sub hc width hx) y (window_sub hc width hy) u

def exact_family (F : CouplingFamily) {C : ℝ} (hc : 0 < C)
    (width : F.lo+4*C ≤ F.hi) : CouplingFamily :=
  windowFamily F hc width (fun x => massless (F.tr x)) fun _ => rfl

theorem extend_family (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (h : ∀ᵐ x ∂volume.restrict (window F C), Carries (F.tr x) false)
    (w : ℝ → Trajectory) (eq : ∀ x, massless (w x) = massless (F.tr x)) (b : ℝ → ℕ → ℕ) :
    ∃ G : CouplingFamily, G.lo = F.lo+C ∧ G.hi = F.lo+4*C-C ∧
      (∀ x, massless (G.tr x) = massless (F.tr x)) ∧
      ∀ᵐ x ∂volume.restrict G.I, Realizes (w x) (G.tr x) (b x) := by
  have choice (x : ℝ) : ∃ y, massless y = massless (F.tr x) ∧
      (Carries (F.tr x) false → Realizes (w x) y (b x)) := by
    by_cases z : Carries (F.tr x) false
    · obtain ⟨y,k,r⟩ := on_template (b x) z (eq x)
      exact ⟨y,k.trans (eq x),fun _ => r⟩
    exact ⟨w x,eq x,fun a => (z a).elim⟩
  choose v k r using choice
  exact ⟨windowFamily F hc width v k,rfl,rfl,k,h.mono r⟩

end PressureWindow

#print axioms PressureWindow.extend_family
