import XuGap.TensorWindow
import XuGap.TensorAxes

/-! The common physical spin basis determines both the slot
coordinates and the diagonal rotation generator on any faithful
chart. A copy of a representation is kept as a whole. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] W) {m : ℕ} (tb : TensorBasis W)

def pullBasis : TensorBasis V := ⟨tb.L,tb.basis.map e.symm⟩

theorem pullBasis.basis (i : tb.L.indices) :
    e ((pullBasis e tb).basis i) = tb.basis i := e.apply_symm_apply _

theorem pullBasis.inject (k : tb.L.copy) (x : tb.space k) :
    e ((pullBasis e tb).inject k x) = tb.inject k x := by
  have he : e.toLinearMap.comp ((pullBasis e tb).inject k) = tb.inject k := by
    apply (Pi.basisFun ℂ (tb.L.places k)).ext
    intro i
    exact (congrArg e ((pullBasis e tb).inject_unit k i)).trans
      ((pullBasis.basis e tb ⟨k,i⟩).trans (tb.inject_unit k i).symm)
  exact LinearMap.congr_fun he x

theorem pullBasis.axis {L : SpinPath} (A : TensorRate L) (v : V) :
    e ((pullBasis e tb).axis A v) = tb.axis A (e v) := by
  have he : e.toLinearMap.comp ((pullBasis e tb).axis A) =
      (tb.axis A).comp e.toLinearMap := by
    apply (pullBasis e tb).ext
    intro k x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      TensorBasis.axis_read,pullBasis.inject,pullBasis.inject,TensorBasis.axis_read]
    rfl
  exact LinearMap.congr_fun he v

variable {tb} (w : TensorWindow tb m)

def pullWindow : TensorWindow (pullBasis e tb) m :=
  ⟨w.keep,w.labels,w.full⟩

theorem pullWindow.read (v : V) : (pullWindow e w).read v = w.read (e v) := by
  funext i
  change ((tb.basis.map e.symm).repr v) (w.labels i) = (tb.basis.repr (e v)) (w.labels i)
  simp

theorem pullWindow.restore (v : SlotSpace m) :
    e ((pullWindow e w).restore v) = w.restore v := by
  have he : e.toLinearMap.comp (pullWindow e w).restore = w.restore := by
    apply (Pi.basisFun ℂ (Fin m)).ext
    intro i
    rw [LinearMap.comp_apply,TensorWindow.restore_unit,TensorWindow.restore_unit]
    exact pullBasis.basis e tb (w.labels i)
  exact LinearMap.congr_fun he v

#print axioms XuGap.SelectedSector.pullBasis
#print axioms XuGap.SelectedSector.pullBasis.basis
#print axioms XuGap.SelectedSector.pullBasis.inject
#print axioms XuGap.SelectedSector.pullBasis.axis
#print axioms XuGap.SelectedSector.pullWindow
#print axioms XuGap.SelectedSector.pullWindow.read
#print axioms XuGap.SelectedSector.pullWindow.restore
end XuGap.SelectedSector
