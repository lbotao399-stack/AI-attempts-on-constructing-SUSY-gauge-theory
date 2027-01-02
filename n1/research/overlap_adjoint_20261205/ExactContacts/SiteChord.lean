import ExactContacts.SiteAction
import ExactContacts.GaugeTube
import LatticeMove.HaarFlip

/-!
# Control of every directed adjacent interchange by the site action
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open LatticeMove

theorem ordered_bound (U : Config n) (x : Site n) {μ ν : Fin 4} (e : μ < ν) :
    ‖1-plaquette U x μ ν‖^2 ≤ 2*siteAction x U := by
  let w := fun i j : Fin 4 => if i < j then ‖1-plaquette U x i j‖^2/2 else 0
  have g (i j) : 0 ≤ w i j := by unfold w; split <;> positivity
  have a : w μ ν ≤ siteAction x U :=
    (Finset.single_le_sum (f:=w μ) (fun i _ => g _ _) (Finset.mem_univ ν)).trans
      (Finset.single_le_sum (f:=fun i => ∑ j, w i j) (fun i _ =>
        Finset.sum_nonneg fun _ _ => g _ _) (Finset.mem_univ μ))
  rw [show w μ ν = _ from if_pos e] at a
  linarith

theorem interchange (U : Config n) (x : Site n) (μ ν : Fin 4) :
    ‖fundamental (U (x,μ) * U (advance x μ,ν)) -
      fundamental (U (x,ν) * U (advance x ν,μ))‖ = ‖1-plaquette U x μ ν‖ := by
  rw [←Marked.chord_right (U (x,ν) * U (advance x ν,μ))⁻¹, mul_inv_cancel,
    show fundamental 1 = 1 from rfl,norm_sub_rev,plaquette_eq,plaq]
  simp only [mul_inv_rev,mul_assoc]

theorem swap_bound (U : Config n) (x : Site n) (μ ν : Fin 4) :
    ‖fundamental (U (x,μ) * U (advance x μ,ν)) -
      fundamental (U (x,ν) * U (advance x ν,μ))‖^2 ≤ 2*siteAction x U := by
  rcases lt_trichotomy μ ν with e|rfl|e
  · rw [interchange]; exact ordered_bound U x e
  · rw [sub_self,norm_zero,zero_pow (by decide)]
    exact mul_nonneg (by norm_num) (site_nonneg _ _)
  rw [norm_sub_rev,interchange]; exact ordered_bound U x e

theorem site_supported {m k : ℕ} {x y : Site n} (h : Near m x y) (p : m+1 ≤ k)
    {U V : Config n} (w : Agree k x U V) : siteAction y U = siteAction y V := by
  have a (μ ν) : plaquette U y μ ν = plaquette V y μ ν := by
    rw [plaquette,plaquette,w _ (h.at_link (by omega) μ),w _ (h.at_link (by omega) ν),
      w _ ((h.next μ).at_link p ν),w _ ((h.next ν).at_link p μ)]
  simp only [siteAction,a]

end ExactContacts.Fluctuation
