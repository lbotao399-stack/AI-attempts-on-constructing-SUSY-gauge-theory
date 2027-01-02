import Mathlib.MeasureTheory.Measure.Haar.Unique
import Retuned
import Paper.Step24
import Paper.Link01

/-!
# The running face mask on the doubled lattice

The paper uses the operator norm, while the flow uses the normalized
Hilbert–Schmidt chord. Their equality here uses the defining SU(2)
representation of dimension two. Both masks keep the wall itself.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.ConnectedCutoff
open Matrix YM.CF
open scoped Matrix.Norms.L2Operator

/-- The port stores a unitary matrix together with its determinant condition. -/
def portLink : SU2 ≃* SU.E where
  toFun g := ⟨⟨g.val,(mem_specialUnitaryGroup_iff.mp g.property).1⟩,
    (mem_specialUnitaryGroup_iff.mp g.property).2⟩
  invFun g := ⟨SU.fund g,mem_specialUnitaryGroup_iff.mpr ⟨SU.fund_U g,SU.fund_det g⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem portLink_mat (g : SU2) : SU.fund (portLink g) = g.val := rfl

theorem port_price (g : SU2) :
    SU.group.price (portLink g) = 1 - (trace g.val).re / 2 := by
  change 1 - (trace g.val).re / ((2 : ℕ) : ℝ) = _
  norm_num

theorem port_chord (g : SU2) : SU.group.chord (portLink g) = size g := by
  have h := (SU.group.price_range (portLink g)).1
  rw [port_price] at h
  rw [← sq_eq_sq₀ (SU.group.chord_nonneg _) (show 0 ≤ size g from norm_nonneg _),
    SU.group.chord_price, port_price, size, size_trace, abs_of_nonneg (by linarith)]
  ring

variable {N : ℕ+}

/-- Identical sites and oriented links in the two conventions. -/
def portLinks (U : GaugeField N) : YM.Lattice.Links (ZMod N.val) SU.E :=
  fun e => portLink (U e)

/-- Traverse the port's four oriented steps in their literal order. -/
theorem port_face (U : GaugeField N) (p : YM.Lattice.Face (ZMod N.val)) :
    YM.Lattice.faceValue (portLinks U) p =
      portLink (plaquette U p.1 p.2.val.1 p.2.val.2) := by
  rcases p with ⟨x,⟨⟨i,j⟩,_⟩⟩
  simp only [YM.Lattice.faceValue,YM.Lattice.square,YM.Lattice.travel,
    YM.Lattice.Step.pos_read,YM.Lattice.Step.vec_pos,
    YM.Lattice.Step.neg_read,YM.Lattice.Step.vec_neg,mul_one]
  rw [show x+YM.Lattice.step i+YM.Lattice.step j-YM.Lattice.step i=x+YM.Lattice.step j by abel,
    show x+YM.Lattice.step i+YM.Lattice.step j+-YM.Lattice.step i-YM.Lattice.step j=x by abel]
  simp only [portLinks,plaquette,map_mul,map_inv,_root_.mul_inv_rev,mul_assoc]
  rfl

theorem port_face_chord (U : GaugeField N) (p : YM.Lattice.Face (ZMod N.val)) :
    SU.group.chord (YM.Lattice.faceValue (portLinks U) p) =
      size (plaquette U p.1 p.2.val.1 p.2.val.2) := by
  rw [port_face, port_chord]

/-- All positive faces of the doubled fine lattice, with no second
constraint on the opposite orientation. -/
theorem faceMask_iff (U : GaugeField (N*2)) (t : ℝ) :
    (∀ p, SU.group.chord (YM.Lattice.faceValue (portLinks U) p) ≤ t) ↔
      U ∈ collar N t := by
  simp_rw [port_face_chord]
  constructor
  · intro h p hp
    exact h (p.1,⟨p.2,hp⟩)
  · intro h p
    exact h (p.1,p.2.val) p.2.property

open MeasureTheory

/-- Both copies use Haar probability. -/
theorem portLink_preserves : MeasurePreserving portLink haar SU.group.probHaar := by
  have hc : Continuous portLink := by
    have h1 : Continuous (fun g : SU2 => (portLink g).val) :=
      Continuous.subtype_mk (show Continuous (fun g : SU2 => g.val)
        from continuous_subtype_val) _
    exact h1.subtype_mk _
  exact MonoidHom.measurePreserving (f := portLink.toMonoidHom) (μ := haar)
    (ν := SU.group.probHaar) hc portLink.surjective (by simp)

/-- No Jacobian or volume factor on the complete link space. -/
theorem portLinks_preserve (N : ℕ+) :
    MeasurePreserving (portLinks (N := N)) (gaugeMeasure N)
      (Measure.pi (fun _ : Lattice N × Fin 4 => SU.group.probHaar)) := by
  exact measurePreserving_pi (fun _ : Lattice N × Fin 4 => haar)
    (fun _ : Lattice N × Fin 4 => SU.group.probHaar)
    (f := fun _ => portLink) (fun _ => portLink_preserves)

/-- The same equality of measures after imposing the sharp cutoff. -/
theorem portLinks_restricted (N : ℕ+) (t : ℝ) :
    MeasurePreserving (portLinks (N := N*2))
      ((gaugeMeasure (N*2)).restrict (collar N t))
      ((Measure.pi (fun _ : Lattice (N*2) × Fin 4 => SU.group.probHaar)).restrict
        {V | ∀ p, SU.group.chord (YM.Lattice.faceValue V p) ≤ t}) := by
  let s : Set (YM.Lattice.Links (ZMod (N*2 : ℕ+).val) SU.E) :=
    {V | ∀ p, SU.group.chord (YM.Lattice.faceValue V p) ≤ t}
  have hs : IsClosed s := by
    simp only [s,Set.setOf_forall]
    refine isClosed_iInter fun p => isClosed_le (SU.group.continuous_chord.comp ?_) continuous_const
    simp only [YM.Lattice.faceValue,YM.Lattice.square,YM.Lattice.travel,
      YM.Lattice.Step.pos_read,YM.Lattice.Step.vec_pos,
      YM.Lattice.Step.neg_read,YM.Lattice.Step.vec_neg]
    fun_prop
  have he : collar N t = portLinks ⁻¹' s := Set.ext fun U => (faceMask_iff U t).symm
  rw [he]
  exact (portLinks_preserve (N*2)).restrict_preimage hs.measurableSet

end Paper.ConnectedCutoff
