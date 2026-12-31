import ChargedWave.Profiles
import ChargedWave.Response
import ChargedWave.Pricing

/-! The reference amplitudes retain the scale, the action of the limiting odd coordinate and the physical profile of OA (18) and (21). -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

def coeff (a₀ mesh I : ℝ) := a₀ ^ 6 * 3 * I / (Real.pi ^ 4 * mesh ^ 4)

theorem coeff_pos {a₀ mesh I : ℝ} (p : 0 < a₀) (q : 0 < mesh) (r : 0 < I) :
    0 < coeff a₀ mesh I := by
  unfold coeff
  positivity

variable {tr : Trajectory}

structure Calibration (R : Renormalization tr) (n : Names) (f g : Test)
    (I : ℝ) : Prop where
  valid : ∃ (l : Chart) (a₀ mesh χ h a A C : ℝ),
    0 < a₀ ∧ 0 < mesh ∧ χ ≠ 0 ∧ 0 < h ∧ 0 < a ∧
    Along (Input l a A C) ∧
    ∀ ε : ℝ, 0 < ε → Along (Comparison R n f g h l
      (coeff a₀ mesh I) (χ^2 * coeff a₀ mesh I) ε)

def Transfer (R : Renormalization tr) (n : Names) : Prop :=
  ∀ f g : Test, TimeOrdered ![f,g] →
    (∀ x ∈ tsupport f, ‖x‖ < 1) → (∀ x ∈ tsupport g, ‖x‖ < 1) →
    ∀ I : ℝ, 0 < I → profileValue f g = I → Calibration R n f g I

variable {R : Renormalization tr} {n : Names}

theorem calibrated {f g : Test} {I : ℝ} (t : TimeOrdered ![f,g])
    (u : 0 < I) (cal : Calibration R n f g I) : Source R n := by
  obtain ⟨l,a₀,mesh,χ,h,a,A,C,p,q,x,y,r,d,s⟩ := cal.valid
  have w := coeff_pos p q u
  exact limit_source t y r (price_windows r d) w (mul_pos (sq_pos_of_ne_zero x) w) s

theorem source_of_transfer (v : Transfer R n) : Source R n := by
  obtain ⟨f,g,t,p,q,I,u,h⟩ := positive_profile
  exact calibrated t u (v f g t p q I u h)

theorem transfer_native {P : Programme} (v : Transfer P.R n) : NativePair P n :=
  source_native (source_of_transfer v)

end ChargedWave

#print axioms ChargedWave.coeff_pos
#print axioms ChargedWave.calibrated
#print axioms ChargedWave.source_of_transfer
#print axioms ChargedWave.transfer_native
