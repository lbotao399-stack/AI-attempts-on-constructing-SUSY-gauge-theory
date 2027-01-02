import ExactContacts.RoutePath

/-!
# Moving one directed edge past an arbitrary suffix of a local path
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open XuGap.MagneticGrid (chord_left)
variable {U : Config n} {x y : Site n} {H : ℝ} {m : ℕ}

def Swaps (U : Config n) (x : Site n) (k : ℕ) (a : ℝ) :=
  ∀ y ∈ cube x k, ∀ μ ν,
    ‖fundamental (U (y,μ)*U (advance y μ,ν)) -
      fundamental (U (y,ν)*U (advance y ν,μ))‖ ≤ a

theorem swaps_of_penalty (g : 0 ≤ β) (p : 1 ≤ R) (u : R^2 = β+1)
    (h : penalty β x k U < H) (v : 1 ≤ H) : Swaps U x k (2*H/R) := by
  intro y j μ ν
  have e := (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f:=fun z => siteAction z U) (fun z _ => site_nonneg _ _) j) (by positivity : 0 ≤ β+1)).trans h.le
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),div_pow,le_div_iff₀ (by positivity),u]
  refine (mul_le_mul_of_nonneg_right (swap_bound U y μ ν) (by positivity : 0 ≤ β+1)).trans ?_
  nlinarith only [e,v]

theorem path_near (h : Near m x y) (l : List (Fin 4)) : Near (m+l.length) x (arrive y l) := by
  induction l generalizing y m with
  | nil => exact h
  | cons μ l ih =>
    rw [List.length_cons,arrive,show m+(l.length+1)=m+1+l.length by omega]
    exact ih (h.next μ)

set_option maxHeartbeats 500000 in
theorem slide (c : Swaps U x k a) (h : Near m x y) (μ : Fin 4)
    (l : List (Fin 4)) (p : m+l.length ≤ k) :
    ‖fundamental (path U y (μ::l)) - fundamental (path U y (l++[μ]))‖ ≤ l.length*a := by
  induction l generalizing y m with
  | nil => simp
  | cons ν l ih =>
    rw [List.length_cons] at p
    have t := c y (in_cube h (show m ≤ k by omega)) μ ν
    have v := ih (h.next ν) (by omega)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fundamental (path U y (ν::μ::l))) _).trans ?_
    have r :
        ‖fundamental (path U y (μ::ν::l)) - fundamental (path U y (ν::μ::l))‖ ≤ a := by
      simp only [path,←mul_assoc,advance_comm y μ ν,Marked.chord_right]
      exact t
    rw [List.cons_append]
    have w : ‖fundamental (path U y (ν::μ::l)) - fundamental (path U y (ν::(l++[μ])))‖ ≤
        l.length*a := by
      change ‖fundamental (U (y,ν) * path U (advance y ν) (μ::l)) -
        fundamental (U (y,ν) * path U (advance y ν) (l++[μ]))‖ ≤ _
      rw [chord_left]
      exact v
    exact (add_le_add r w).trans_eq (by simp;ring)

end ExactContacts.Fluctuation
