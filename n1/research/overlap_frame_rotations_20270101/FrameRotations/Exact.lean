import FrameRotations.Near
import FrameRotations.Tower

/-! The corrected frame commutes with rotations at every index. It keeps the original scale and charge sequence and is asymptotic to the input in both directions. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {F : Frame freeM T} {l : LabelRotations T}

def adjusted (A : ∀ n, Level F l n) : Frame freeM T where
  J N i := (chain A i N).val.e
  c := F.c
  r := F.r
  step N i := fits_chain A i N

def Exact (l : LabelRotations T) (H : Frame freeM T) : Prop :=
  ∀ N i g v, H.J N i (action l N g v) = freeM.rot N g (H.J N i v)

theorem adjusted_exact (A : ∀ n, Level F l n) : Exact l (adjusted A) :=
  fun N i => (chain A i N).val.fixed

theorem adjusted_near (A : ∀ n, Level F l n) : Near F (adjusted A) := by
  intro N x
  apply ((A N).tends x).congr'
  filter_upwards [permanent A N] with i e
  exact (e _).symm

theorem coherent (h : Rotations l F) :
    ∃ H : Frame freeM T, H.c = F.c ∧ H.r = F.r ∧ Exact l H ∧ Near F H :=
  ⟨adjusted (levels h),rfl,rfl,adjusted_exact _,adjusted_near _⟩

theorem Exact.tests (h : Exact l F) : Rotations l F := by
  have q (N) (k : K) : Read l F N k := by
    intro j
    simp only [transported,LinearMap.comp_apply,LinearEquiv.coe_coe,h N,
      LinearEquiv.apply_symm_apply]
    exact tendsto_const_nhds
  exact fun N => ⟨q N first,q N second⟩

end FrameRotations

#print axioms FrameRotations.adjusted_exact
#print axioms FrameRotations.adjusted_near
#print axioms FrameRotations.coherent
#print axioms FrameRotations.Exact.tests
