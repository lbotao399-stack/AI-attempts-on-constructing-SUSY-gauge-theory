import SectorGap.CurrentBox

/-!
# A calibration test in ordinary finite expectations only

Check the column at one spin and direction, modulo free null fields.
The one-component calculation locks the other entries, and the mirrored
column is fixed by the actual reflection.
-/

noncomputable section
open LatticeGap LatticeDag.Energy ChargeCalibration
namespace SectorGap.FiniteCell

def Direct (d : Cost) (W ε : ℝ) (I : ℕ) (f : CouplingFamily) (x : ℝ) (i N : ℕ) : Prop :=
  ∃ (R : Renormalization (f.tr x)) (u : Plateau) (m : ℕ) (s t : ℂ)
      (p : Frame) (w : Direction) (b : Tests) (a : ℝ) (Q : Scalar),
    let X := box R u m s t
    Nonempty (Column d W p w) ∧
    X.U 0 0 - (∑ j, column p w j • basis j 0 0) ∈ freeNull ∧
    Low b ∧ Measured d.free p w (ordinary X i N p b) a ∧
    Trace f x i N Q a (X.charge i N) ε ∧
    (∀ α ν, ‖X.entry i N α ν‖ ≤ d.cap*W) ∧
    (I ≤ i → Signed X i N (X.charge i N) ε)

theorem Direct.probe {d : Cost} {W ε : ℝ} {I : ℕ} {f : CouplingFamily}
    {x : ℝ} {i N : ℕ} (h : Direct d W ε I f x i N) :
    Probe d W ε I f x i N := by
  obtain ⟨R,u,m,s,t,p,w,b,a,Q,g,e,l,r,j,c,v⟩ := h
  let X := box R u m s t
  have U : X.U = LatticeSymm.current s t := rfl
  let C : Currents X p w := explicit U rfl ((one_component R u m s t p w).mp e)
  refine ⟨p,w,X,C,b,a,Q,g,?_,j,c,fun hi => ?_⟩
  · rw [all_readings i N C rfl rfl rfl l]
    exact r
  exact (v hi).panel U rfl (fun _ => rfl)

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.Direct.probe
