import SectorGap.CellWords
import SectorGap.CutoffTrace
import SectorGap.CalibratedSign

/-!
# A single finite-box test for both bounds

The stress, calibration, plateau, and (at large period) reflection
measurements share one cutoff. No agreement of auxiliary parameters
at different cutoffs is required.
-/

noncomputable section
open LatticeGap LatticeDag.Energy ChargeCalibration
namespace SectorGap.FiniteCell

def Probe (d : Cost) (W ε : ℝ) (I : ℕ) (f : CouplingFamily) (x : ℝ) (i N : ℕ) : Prop :=
  ∃ (p : Frame) (w : Direction) (X : FluxTest.Box (f.tr x)) (b : Currents X p w)
      (t : Tests) (a : ℝ) (u : Scalar),
    Nonempty (Column d W p w) ∧
    Measured d.free p w (b.rows i N t) a ∧
    Trace f x i N u a (X.charge i N) ε ∧
    (∀ α ν, ‖X.entry i N α ν‖ ≤ d.cap*W) ∧
    (I ≤ i → Calibrated.PanelAt X i N (X.charge i N) ε)

variable {d : Cost} {W ε x : ℝ} {i N I : ℕ} {f : CouplingFamily}

theorem Probe.absolute (h : Probe d W 1 I f x i N) (pw : 1 ≤ W)
    (hs : speed f x i N = 1) (hr : 0 < rat (f.tr x) i N) :
    |energy (f.tr x) i N| ≤ ((4*d.cap+2)/d.floor)*W^2 := by
  obtain ⟨p,w,X,b,t,a,u,⟨C⟩,m,z,k,_⟩ := h
  exact absolute_energy pw d.pos (C.floor m) (FluxTest.charge_bound k) (z.fit hs hr)

theorem Probe.lower (h : Probe d W ε I f x i N) (pw : 0 < W) (he : 0 < ε)
    (hi : I ≤ i) (hs : speed f x i N = 1) (hr : 0 < rat (f.tr x) i N) :
    -energy (f.tr x) i N ≤ 84774*ε*W / d.floor := by
  obtain ⟨p,w,X,b,t,a,u,⟨C⟩,m,z,_,k⟩ := h
  exact sign_energy pw d.pos (C.floor m) (z.fit hs hr) (k hi).upper he

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.Probe.absolute
#print axioms SectorGap.FiniteCell.Probe.lower
