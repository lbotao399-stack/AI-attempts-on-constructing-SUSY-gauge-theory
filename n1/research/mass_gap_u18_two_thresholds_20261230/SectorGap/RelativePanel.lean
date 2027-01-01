import SectorGap.CurrentBox
import SectorGap.CutoffGrid

/-!
# A sign certificate on a single finite lattice

The response and its calibration may shrink or grow without a common
rate. The trace and reflection budgets are relative to a positive
number obtained from the seven measured rows on that very lattice.
-/

noncomputable section
open LatticeGap LatticeDag.Energy ChargeCalibration
namespace SectorGap.FiniteCell

def RelativePanel (f : CouplingFamily) (x : ℝ) (i N : ℕ) (ε : ℝ) : Prop :=
  ∃ (R : Renormalization (f.tr x)) (u : Plateau) (m : ℕ)
      (p : Frame) (w : Direction) (b : Free) (t : Tests)
      (Q : Scalar) (a τ σ : ℝ),
    let X := box R u m (column p w 0) (column p w 1)
    Measured b p w (ordinary X i N p t) a ∧
    Trace f x i N Q a (X.charge i N) τ ∧
    Signed X i N (X.charge i N) σ ∧
    2*τ + 84772*σ ≤ ε*(b.c*gain p/4)

theorem RelativePanel.bound {s : BareRunning.Schedule} {x ε : ℝ} {i N : ℕ}
    (t : RelativePanel s.family x i N ε) (hx : 0 < x) (he : 0 < ε)
    (hr : 0 < ZeroGrid.Listing.rawRatio s.family i N x) :
    -energy (s.family.tr x) i N ≤ ε := by
  obtain ⟨R,u,m,p,w,b,v,Q,a,τ,σ,h,j,k,r⟩ := t
  have lower := h.calibration.2.2.2
  have pos : 0 < b.c*gain p/4 := div_pos (mul_pos b.hc (gain_pos p)) (by norm_num)
  have tr := j.fit (speed_one s hx i N) hr
  have q := (k.panel (s := column p w 0) (t := column p w 1) rfl rfl (fun _ => rfl)).upper
  apply le_of_mul_le_mul_left _ (pos.trans_le lower)
  linarith only [(abs_le.mp tr).1,q,r,mul_le_mul_of_nonneg_left lower he.le]

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.RelativePanel.bound
