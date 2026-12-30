import SeaGeometry.Scales

/-! The factor of the lattice spacing is restored once, after the signed sum at each common root. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots

def envelope (B r : ℕ) (P d a : ℝ) : ℝ :=
  (B:ℝ)*P*((4*(r:ℝ)+1)^4 + d^4)*a ^ ((4:ℝ)/5)

theorem rescale {a d P : ℝ} {n : ℕ} (ha : 0 < a) (h₁ : a ≤ 1)
    (hd : (n:ℝ)*a ≤ d) (hP : 0 ≤ P) (B r : ℕ) :
    a * cap n B (r * depth a) P (P*a^8) ≤ envelope B r P d a := by
  have h : max (P - P*a^8) 0 ≤ P :=
    max_le (sub_le_self _ (by positivity)) hP
  have hnear := mul_le_mul_of_nonneg_left (near_scale ha h₁ r)
    (show 0 ≤ (B:ℝ)*P by positivity)
  have hfar := mul_le_mul_of_nonneg_left (far_scale ha h₁ hd)
    (show 0 ≤ (B:ℝ)*P by positivity)
  unfold cap envelope
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h (by positivity)) le_rfl) ha.le) ?_
  linarith only [hnear,hfar]

variable {s : ActualU1ResidualStage}

def PerPair (s : ActualU1ResidualStage) {ι : Type*} (x : Site s.reference.geometry.n)
    (I : Finset ι) (p : ι → Route x) (r : ℕ) (P : ℝ) : Prop :=
  SignedBounds s (x,0) I p (depth s.reference.spacing)
    (r * depth s.reference.spacing) P (P*s.reference.spacing^8)

theorem one_root (hs : 0 < s.rho) {ι : Type*} {x : Site s.reference.geometry.n}
    {I : Finset ι} {p : ι → Route x} {B r : ℕ} {P : ℝ}
    (h : PerPair s x I p r P) (hP : 0 ≤ P) (hr : 4 ≤ r)
    (hp : ∀ i ∈ I, monotone (p i).path)
    (ho : occupancy I (fun i => (p i).stop) B) {c : ι → ℂ}
    (hc : ∑ i ∈ I, ‖c i‖ ^ 2 ≤ 1) (a : Fin 3) :
    budget s (packet (x,a) I c p) ≤ cap s.reference.geometry.n B
      (r * depth s.reference.spacing) P (P*s.reference.spacing^8) := by
  rw [packet_price hs x a]
  exact unit_packet hs h (by positivity) hp (Nat.mul_le_mul_right _ hr) ho hc

#print axioms XuGap.SeaGeometry.envelope
#print axioms XuGap.SeaGeometry.rescale
#print axioms XuGap.SeaGeometry.PerPair
#print axioms XuGap.SeaGeometry.one_root

end XuGap.SeaGeometry
