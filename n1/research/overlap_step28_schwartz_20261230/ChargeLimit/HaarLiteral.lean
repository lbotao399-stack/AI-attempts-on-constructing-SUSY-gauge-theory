import ChargeLimit.HaarIndex
import ChargeLimit.HaarFactor

/-! The coarse fermion links and every canonical forward plaquette
based on the odd sublattice are jointly independent under product Haar. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

def coarse (N : ℕ+) : Chart (Edge N) (Edge (N*2)) where
  slot := straight N
  L U p := U (fineSite p.1,p.2)
  R _ := 1
  left_cont := continuous_pi fun _ => continuous_apply _
  right_cont := continuous_const
  fixed h := ⟨funext fun _ => h _ (base_straight _ _),rfl⟩

lemma inv_pair (e f : E) : Continuous (fun U : Links E => (U e * U f)⁻¹) := by
  have he : Continuous (fun U : Links E => U e) := continuous_apply _
  have hf : Continuous (fun U : Links E => U f) := continuous_apply _
  exact (he.mul hf).inv

def faces (N : ℕ+) : Chart (Square N) (Edge (N*2)) where
  slot := transverse N
  L U p := U (fineSite p.1,p.2.val.1)
  R U p := (U (fineSite p.1,p.2.val.2) * U (edge p.1 p.2.val.2 p.2.val.1))⁻¹
  left_cont := continuous_pi fun _ => continuous_apply _
  right_cont := continuous_pi fun p => inv_pair (fineSite p.1,p.2.val.2) (edge p.1 p.2.val.2 p.2.val.1)
  fixed h := by
    refine ⟨funext fun _ => h _ (base_transverse _ _),funext fun p => ?_⟩
    rw [h _ (base_transverse p.1 p.2.val.2),h _ (transverse_not (x:=p.1) p.2.property.le)]

def squares (U : GaugeField (N*2)) : Links (Square N) :=
  fun p => plaquette U (fineSite p.1) p.2.val.1 p.2.val.2

lemma coarse_eq (N : ℕ+) : (coarse N).read = fermionLinks (N:=N) := by
  funext U p
  change U (fineSite p.1,p.2) * U (edge p.1 p.2 p.2) * 1 = _
  rw [mul_one]
  rfl

lemma faces_eq (N : ℕ+) : (faces N).read = squares (N:=N) := rfl

lemma coarse_fixed (U : GaugeField (N*2)) (W : Links (Square N)) :
    fermionLinks ((faces N).fill U W) = fermionLinks U := by
  have h := (faces N).away U W
  funext p
  exact congrArg₂ (· * ·) (h _ (base_transverse p.1 p.2))
    (h _ (transverse_not (x:=p.1) (le_refl p.2)))

theorem coarse_law (N : ℕ+) :
    MeasurePreserving (fermionLinks (N:=N)) (gaugeMeasure (N*2)) (gaugeMeasure N) := by
  rw [← coarse_eq]
  exact (coarse N).read_law

theorem joint_law (N : ℕ+) :
    MeasurePreserving (fun U => (fermionLinks U,squares (N:=N) U)) (gaugeMeasure (N*2))
      ((gaugeMeasure N).prod (law (Square N))) :=
  (faces N).joint (coarse_law N) coarse_fixed

end ChargeLimit.Haar
