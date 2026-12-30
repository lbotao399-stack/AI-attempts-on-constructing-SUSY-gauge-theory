import SectorFourth.Word
import LatticeGap.Nonfree

/-! A single translate difference centres the same test in every sector. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}

def balanced (f : Test) : Prop :=
  ∃ (g g' : Test) (y : E4), (∀ x, g' (x + y) = g x) ∧ f = g - g'

theorem mean_shift (h : Fields T) (V : T.L) {g g' : Test} (y : E4)
    (he : ∀ x, g' (x + y) = g x) :
    mean T (T.field V g) = mean T (T.field V g') := by
  have hv : (⟨T.U.trans y T.Ω, PoincareRep.trans_mem T.Ω.2 y⟩ : T.U.smooth) = T.Ω :=
    Subtype.ext (h.vacuum_trans y)
  have hf := h.field_trans V y g g' he T.Ω
  rw [hv] at hf
  unfold mean
  rw [← (T.U.trans y).inner_map_map (T.Ω : T.H) (T.field V g T.Ω : T.H),
    h.vacuum_trans, hf]

theorem mean_zero (h : Fields T) (V : T.L) {f : Test} (hf : balanced f) :
    mean T (T.field V f) = 0 := by
  obtain ⟨g,g',y,he,rfl⟩ := hf
  rw [map_sub]
  have e := mean_shift h V y he
  unfold mean at *
  simp only [LinearMap.sub_apply, Submodule.coe_sub,inner_sub_right,e,sub_self]

theorem centred_eq (h : Fields T) (V : T.L) {f : Test} (hf : balanced f) :
    LatticeGap.centred T V f = T.field V f := by
  rw [centred, mean_zero h V hf, zero_smul, sub_zero]

#print axioms SectorFourth.balanced
#print axioms SectorFourth.mean_shift
#print axioms SectorFourth.mean_zero
#print axioms SectorFourth.centred_eq

end SectorFourth
end
