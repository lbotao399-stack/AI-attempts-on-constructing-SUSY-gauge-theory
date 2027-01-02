import ActualEvenRootsComplex
import YM.CF.Fixed.Voltage.Grant
import YM.CF.Fixed.Voltage.MineV
/-! Small readdressing savings. Same Auth powers and locality requirements. -/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxHeartbeats 520000
noncomputable section
namespace YM.CF.Fixed.Voltage
open Function NormedSpace Filter Metric Finset Lattice Wilson SU Scree Skye Fock Lat Cube MeasureTheory Vow RG Rue Spire Scroll
open Vow Ione Beau YM.CF.Scree.EvenSource
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.L2Operator InnerProductSpace Classical
attribute [local instance] opCStarAlgebra
variable {n:Side}{x a b h u v:ℝ}(P:BudgetPoint)(D:Support (More n)){R Q:ForceBudget n}{E E':RegBudget n}
variable {K:ℕ}(τ:Sweep n→Prop)
local notation "N"=> More n
local notation "A"=> deck_F P D
lemma cloudyEven(u: EvenDark τ R P h a)(v: EvenDark τ Q P h b):EvenDark τ (R+Q) P h (a+b):=by
 obtain ⟨f,g,t⟩:=u.weight; obtain ⟨c,p,x⟩:=v.weight; refine ⟨⟨f+c,fun i=> Roots.EvenSource.dom_h i _ _ (g i) (p i),fun i=>?_⟩,fun s S V B X W T p=> (congrArg₂ (·+·) (u.face s S V B X W T p) (v.face s S V B X W T p)).trans (map_add ..).symm⟩
 let κ(z:Force n→ℝ):=fun j:Force n=>if i∈j.val.1.val.2 then P.mass j.val.1.val.2 (z j) else 0; have heB(j):κ (f+c) j=κ f j+κ c j:=by
   unfold κ; split; · unfold BudgetPoint.mass; rw [Pi.add_apply,mul_add]
   exact (zero_add ..).symm
 change (∑ j,κ (f+c) j) ≤ a+b; simp_rw [heB,sum_add_distrib]; exact add_le_add (t _) (x i)
end YM.CF.Fixed.Voltage
