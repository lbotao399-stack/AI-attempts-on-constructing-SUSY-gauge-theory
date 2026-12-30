import FittedCoupling.Paths
import XuGap.ActualU03FitReality948

/-!
# Admissible local domains of an arbitrary depth

At step j only the coordinate j+1 is presented to the reset, along with
the state already computed from strictly finer levels. The coarse
coordinates are unconstrained, even along complex curves.
-/

noncomputable section

open Set
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03CauchyLine948
open XuGap.ActualU03FitReality948 XuGap.ActualU03Ray948

namespace FittedCoupling

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [StarAddMonoid E]
    {c : Trial n} {r : Fin (n+1) → ℝ}

def slot (c : Trial n) (r : Fin (n+1) → ℝ) (s : Fin (n+1)) : Set ℂ :=
  {v | ‖v - c s‖ < 3 * r s}

def input (c : Trial n) (r : Fin (n+1) → ℝ) (w : Fin (n+1) → Room E)
    (j : Fin n) : Set (ℂ × E) := slot c r j.succ ×ˢ (w j.succ).domain

theorem slot_reflect (hc : conjugate c = c) (r : Fin (n+1) → ℝ) (s : Fin (n+1)) :
    MapsTo star (slot c r s) (slot c r s) := by
  intro v hv
  have he : star (c s) = c s := congrFun hc s
  change ‖star v - c s‖ < 3 * r s
  rw [← he, ← star_sub, norm_star]
  exact hv

theorem input_reflect [NormedStarGroup E] (hc : conjugate c = c)
    (r : Fin (n+1) → ℝ) (w : Fin (n+1) → Room E) (j : Fin n) :
    MapsTo star (input c r w j) (input c r w j) :=
  fun _ hx => ⟨slot_reflect hc r j.succ hx.1, room_reflect _ hx.2⟩

/-- The finite-list tests and allowances are all local. There are no
whole-tail estimates or fixed points among the data. -/
structure LocalArrays (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] (c : Trial n) (r : Fin (n+1) → ℝ) where
  real : conjugate c = c
  room : Fin (n+1) → Room E
  start : Entry (slot c r (Fin.last n)) (room (Fin.last n))
  update : ∀ j : Fin n, Entry (input c r room j) (room j.castSucc)
  read : ∀ j : Fin n, Readings (ℂ × E) (input c r room j)

/-- A choice of the correction allowance at each level. -/
structure Schedule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] (c : Trial n) (r : Fin (n+1) → ℝ) (d : ℕ → ℝ)
    extends LocalArrays E c r where
  budget : ∀ j, (read j).price ≤ d j.val

/-- Test only the finer coordinates. In particular this imposes no
regularity or size condition on coordinates at or below j. -/
structure TailPath (j : ℕ) (c : Trial n) (r : Fin (n+1) → ℝ) (U : Set ℂ)
    (v : ℂ → Trial n) : Prop where
  opened : IsOpen U
  inside : MapsTo v U (tailBox j c r)
  hol : ∀ s : Fin (n+1), j < s.val → DifferentiableOn ℂ (fun z => v z s) U

theorem coordinate_tracks {j : ℕ} {U : Set ℂ} {v : ℂ → Trial n}
    (p : TailPath j c r U v) (s : Fin (n+1)) (hs : j < s.val) :
    Tracks U (slot c r s) (fun z => v z s) (fun z => conjugate (v z) s) where
  maps _ hz := p.inside hz s hs
  hol := p.hol s hs
  reflected _ _ := rfl

theorem tail_open (j : ℕ) (c : Trial n) (r : Fin (n+1) → ℝ) :
    IsOpen (tailBox j c r) := by
  have he : tailBox j c r =
      ⋂ s : {s : Fin (n+1) // j < s.val}, {b : Trial n | ‖b s.val - c s.val‖ < 3 * r s.val} := by
    ext b
    simp [tailBox]
  rw [he]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const

theorem ray_path (j : ℕ) (c : Trial n) (r : Fin (n+1) → ℝ) (b b' : Trial n) :
    TailPath j c r {z | ray b b' z ∈ tailBox j c r} (ray b b') := by
  have hr : Differentiable ℂ (ray b b') := by
    unfold ray
    fun_prop
  exact ⟨(tail_open j c r).preimage hr.continuous, fun _ hz => hz,
    fun s _ => (differentiableOn_pi.mp hr.differentiableOn) s⟩

end FittedCoupling

#print axioms FittedCoupling.slot_reflect
#print axioms FittedCoupling.input_reflect
#print axioms FittedCoupling.coordinate_tracks
#print axioms FittedCoupling.tail_open
#print axioms FittedCoupling.ray_path
