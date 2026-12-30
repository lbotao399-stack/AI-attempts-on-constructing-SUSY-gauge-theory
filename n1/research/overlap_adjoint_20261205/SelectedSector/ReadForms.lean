import SelectedSector.Reading

/-! Operations used on the same raw heat observations. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}

variable (A B : Reading S)

def Reading.pull {U V : Module.End ℂ S.resolution.smooth}
    (hU : ActualSeminormRegular S U) (hV : ActualSeminormRegular S V) : Reading S where
  test n x y := A.test n (U x) (V y)
  origin := {
    toFun := fun x => (A.origin (U x)).comp V
    map_add' := fun x y => by ext z; simp only [map_add,LinearMap.add_apply,LinearMap.comp_apply]
    map_smul' := fun z x => by
      ext y
      simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,LinearMap.comp_apply] }
  limit x y := A.limit _ _
  smooth ha hb := A.smooth (ha.map hU) (hb.map hV)

def Reading.adj : Reading S where
  test n x y := conj (A.test n y x)
  origin := {
    toFun := fun x => {
      toFun := fun y => star (A.origin y x)
      map_add' := fun u v => by simp [map_add,LinearMap.add_apply]
      map_smul' := fun z u => by simp [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul] }
    map_add' := fun u v => by ext w; simp [map_add,LinearMap.add_apply]
    map_smul' := fun z u => by ext w; simp [map_smul,smul_eq_mul,LinearMap.smul_apply] }
  limit x y := Complex.continuous_conj.continuousAt.tendsto.comp (A.limit y x)
  smooth ha hb := Complex.continuous_conj.continuousAt.tendsto.comp (A.smooth hb ha)

def Reading.add : Reading S where
  test n x y := A.test n x y + B.test n x y
  origin := A.origin + B.origin
  limit x y := (A.limit x y).add (B.limit x y)
  smooth ha hb := (A.smooth ha hb).add (B.smooth ha hb)

def Reading.scale (c : ℂ) : Reading S where
  test n x y := c * A.test n x y
  origin := c • A.origin
  limit x y := (A.limit x y).const_mul c
  smooth ha hb := (A.smooth ha hb).const_mul c

def Reading.combine {J : Type} (Z : Finset J) (c : J → ℂ) (F : J → Reading S) : Reading S where
  test n x y := ∑ j ∈ Z, c j * (F j).test n x y
  origin := ∑ j ∈ Z, c j • (F j).origin
  limit x y := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact tendsto_finset_sum _ fun j _ => ((F j).limit x y).const_mul (c j)
  smooth {a b x y} ha hb := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact tendsto_finset_sum _ fun j _ => ((F j).smooth ha hb).const_mul (c j)

#print axioms XuGap.SelectedSector.Reading.pull
#print axioms XuGap.SelectedSector.Reading.adj
#print axioms XuGap.SelectedSector.Reading.add
#print axioms XuGap.SelectedSector.Reading.scale
#print axioms XuGap.SelectedSector.Reading.combine
end XuGap.SelectedSector
