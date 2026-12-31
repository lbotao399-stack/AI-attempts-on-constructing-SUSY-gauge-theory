import ChargedWave.Controls

/-! All calibrations, including the endpoint examples, arise from ordinary ordered bilinear forms. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

abbrev Plane := Fin 2 → ℂ

def form (a : Readings) : Plane →ₗ[ℂ] Plane →ₗ[ℂ] ℂ where
  toFun v :=
    { toFun := fun w => a.plus * v 0 * w 0 - a.minus * v 1 * w 1 + a.skew * v 1 * w 0
      map_add' := by intros; simp only [Pi.add_apply]; ring
      map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro t
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    ring
  map_smul' := by
    intro v w
    apply LinearMap.ext
    intro t
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

def l : Plane := ![1/2,1/2]
def r : Plane := ![1/2,-1/2]

theorem exact_rows (a : Readings) :
    channels (form a) (evenMode 1 l r) (oddMode 1 l r) = a := by
  cases a
  simp [channels, form, evenMode, oddMode, l, r]
  norm_num

theorem ordered_zero : form (worst 1 0) l r = 0 := by
  rw [← recover_pair (form (worst 1 0)) l r one_ne_zero one_ne_zero, exact_rows, inv_one]
  exact no_margin.2.2.2

end ChargedWave

#print axioms ChargedWave.exact_rows
#print axioms ChargedWave.ordered_zero
