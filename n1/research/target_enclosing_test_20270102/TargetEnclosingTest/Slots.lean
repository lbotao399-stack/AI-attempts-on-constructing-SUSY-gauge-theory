import TargetEnclosingTest.Reading

/-! Place a single test in a component of the original tensor. Both the projection and the axial term are applied after placement. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
abbrev Triple := I4 × I4 × I4
abbrev Array3 := I4 → I4 → I4 → Tst

def place (a : Triple) (f : Tst) : Array3 :=
  fun i j k => if (i,j,k) = a then f else 0

def component (T : Array3) (a : Triple) : Tst := T a.1 a.2.1 a.2.2

theorem decompose (T : Array3) : ∑ a, place a (component T a) = T := by
  funext i j k
  simp [Finset.sum_apply,place,component]

variable (Θ : I4 → I4 → Tst →ₗ[ℂ] ℂ) (R : I4 → Tst →ₗ[ℂ] ℂ) (o : ℂ)

theorem add_project (T U : Array3) : project (T + U) = project T + project U := by
  have m : anti (T + U) = anti T + anti U := by
    funext i j k
    simp only [anti, Pi.add_apply]
    module
  funext i j k
  simp only [project,m,Pi.add_apply,trace,Finset.sum_add_distrib,smul_add,smul_sub]
  abel

theorem read_add (T U : Array3) :
    reading Θ R o (T + U) = reading Θ R o T + reading Θ R o U := by
  simp only [reading,add_project,axialTest,Pi.add_apply,map_add,Finset.sum_add_distrib,
    smul_add,mul_add]
  ring

def evaluator : Array3 →+ ℂ where
  toFun := reading Θ R o
  map_add' := read_add Θ R o
  map_zero' := by simpa using (read_add Θ R o 0 0).symm

def entry (a : Triple) : Tst →+ ℂ :=
  (evaluator Θ R o).comp
    { toFun := place a
      map_add' := by intro f g; funext i j k; simp [place];split <;> simp
      map_zero' := by funext i j k; simp [place] }

theorem contributions (T : Array3) :
    reading Θ R o T = ∑ a, entry Θ R o a (component T a) := by
  calc
    _ = evaluator Θ R o (∑ a, place a (component T a)) := by rw [decompose];rfl
    _ = _ := by rw [map_sum];rfl

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Triple
#print axioms TargetEnclosingTest.Array3
#print axioms TargetEnclosingTest.place
#print axioms TargetEnclosingTest.component
#print axioms TargetEnclosingTest.decompose
#print axioms TargetEnclosingTest.add_project
#print axioms TargetEnclosingTest.read_add
#print axioms TargetEnclosingTest.evaluator
#print axioms TargetEnclosingTest.entry
#print axioms TargetEnclosingTest.contributions
