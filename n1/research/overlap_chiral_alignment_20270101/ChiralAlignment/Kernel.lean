import ChiralAlignment.Coordinates
import ChiralAlignment.Relative
import ChiralAlignment.SpinOnly

/-! Detect the kernel from one free scalar. Different pencils may be seen at different levels. No anticommutator, charge square, current variation or assumption about the two names being independent is needed. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
namespace ChiralAlignment

variable {T : Theory} {F : Frame freeM T}

def Axis (F : Frame freeM T) (p m : T.dim 6) : Prop :=
  ∀ z : ℂ, Seen F 1 pick (m - z • p)

/-- Only the two scalar rotation laws and spin of the dotted charges enter here. -/
theorem kernel (f : F.Free3) {p m : T.dim 6} (s : ChargeSpinT T)
    (sc : ∀ g, T.rot g p = p) (sb : ∀ g, T.rot g m = m)
    (dp : T.δb 1 p ∈ T.dim 7) (dm : T.δb 1 m ∈ T.dim 7)
    (h : Axis F p m) :
    (∀ i, T.δb i p = 0) ∧ T.δb 1 m ≠ 0 := by
  have r (z : ℂ) : T.δb 1 m ≠ z • T.δb 1 p := by
    have w := not_closed f (h z)
    rwa [Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul,sub_ne_zero] at w
  exact line f.same s sc sb dp dm r

theorem exact_kernel {p m : T.dim 6} (h : (∀ i, T.δb i p = 0) ∧ T.δb 1 m ≠ 0)
    (a b : ℂ) : (∀ i, T.δb i (a • (p:T.L) + b • (m:T.L)) = 0) ↔ b = 0 := by
  simp only [map_add,map_smul,h.1,smul_zero,zero_add]
  exact ⟨fun w => (smul_eq_zero.mp (w 1)).resolve_right h.2,fun e _ => by rw [e,zero_smul]⟩

end ChiralAlignment

#print axioms ChiralAlignment.kernel
#print axioms ChiralAlignment.exact_kernel
