import ExactContacts.PathInterchange
import ExactContacts.LocalReach
import PairedWords.GaugeHop

/-!
# A local axial frame with explicit cost and the literal untwisted link action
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
open TwistedVacuum (gauge)
variable {U : Config n} {x y : Site n} {H : ℝ} {m : ℕ}

def frame (U : Config n) (x y : Site n) := (path U x (route x y))⁻¹

theorem frame_step (h : Near m x y) (c : Swaps U (origin x m) (8*m) a)
    (p : 0 ≤ a) (u : 2*m+1 < n) (μ : Fin 4) :
    let g := frame U (origin x m)
    ‖fundamental (g y * (g (advance y μ))⁻¹) - fundamental (U (y,μ))‖ ≤
      (8*m:ℕ)*a := by
  let z := origin x m
  have d := length_bound h μ
  obtain ⟨l,r,e,t⟩ := insert_route z y μ (by unfold z;omega)
  have w := route_length h
  change (route z y).length ≤ 8*m at w
  rw [e,List.length_append] at w
  have b := slide c (path_near (Near.same z) l) μ r (by omega)
  have i : ‖fundamental (path U z (route z (advance y μ))) -
      fundamental (path U z (route z y ++ [μ]))‖ ≤ (8*m:ℕ)*a := by
    rw [t,e,List.append_assoc,path_append,path_append U z l (r++[μ]),chord_left]
    exact b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) p)
  rw [path_append,arrive_route,show path U y [μ] = U (y,μ) by simp [path]] at i
  change ‖fundamental ((path U z (route z y))⁻¹ *
    ((path U z (route z (advance y μ)))⁻¹)⁻¹) - fundamental (U (y,μ))‖ ≤ _
  rw [inv_inv,←chord_left (path U z (route z y)),mul_inv_cancel_left]
  exact i

theorem frame_close (h : penalty β (origin x m) (8*m) U < H)
    (g : 0 ≤ β) (p : 1 ≤ R) (u : R^2 = β+1) (v : 1 ≤ H) (k : 2*m+1 < n)
    {V : Config n} (w : ∀ l, ‖(1:Mat2) - fundamental (V l)‖ ≤ 2/R) :
    Neighbour (region x m) ((2+(8*m:ℕ)*(2*H))/R)
      (gauge ∅ (frame U (origin x m)) V) U := by
  let f := frame U (origin x m)
  rintro ⟨y,μ⟩ e
  have b := frame_step (near_of_mem e) (swaps_of_penalty g p u h v) (by positivity) k μ
  have a : ‖fundamental (gauge ∅ f V (y,μ)) - fundamental (f y * (f (advance y μ))⁻¹)‖ ≤ 2/R := by
    rw [PairedWords.gauge_at,Marked.chord_right]
    have j := chord_left (f y) (V (y,μ)) 1
    rw [mul_one,show fundamental 1 = 1 from rfl,norm_sub_rev _ (1:Mat2)] at j
    exact j.trans_le (w _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fundamental (f y * (f (advance y μ))⁻¹)) _).trans ?_
  exact (add_le_add a b).trans_eq (by ring)

end ExactContacts.Fluctuation
