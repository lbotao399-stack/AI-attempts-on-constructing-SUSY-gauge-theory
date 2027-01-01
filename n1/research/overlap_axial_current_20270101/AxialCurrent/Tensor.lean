import AxialCurrent.Data

/-! The two undotted indices are adjacent, followed by the two dotted indices. Use the same alternating array for the two contractions. -/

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
namespace AxialCurrent

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev Four (V : Type*) := Fin 2 → Fin 2 → Fin 2 → Fin 2 → V

def pairAct (A : SL2) (x : Fin 2 → Fin 2 → V) (i j : Fin 2) : V :=
  ∑ a, ∑ b, ((A⁻¹).1 i a * (A⁻¹).1 j b) • x a b

def act (A B : SL2) (x : Four V) (j i k l : Fin 2) : V :=
  pairAct A (fun b a => pairAct B (x b a) k l) j i

def scalar (x : Four V) : V := (x 0 1 0 1 - x 1 0 0 1) - (x 0 1 1 0 - x 1 0 1 0)

def insert (v : V) : Four V := fun j i k l => (eps j i * eps k l) • v

theorem pair_cut (A : SL2) (x : Fin 2 → Fin 2 → V) :
    pairAct A x 0 1 - pairAct A x 1 0 = x 0 1 - x 1 0 := by
  have k := (A⁻¹).property
  rw [Matrix.det_fin_two] at k
  simp only [pairAct, Fin.sum_univ_two]
  calc
    _ = ((A⁻¹).1 0 0 * (A⁻¹).1 1 1 - (A⁻¹).1 0 1 * (A⁻¹).1 1 0) • (x 0 1 - x 1 0) := by module
    _ = _ := by rw [k,one_smul]

theorem scalar_act (A B : SL2) (x : Four V) : scalar (act A B x) = scalar x := by
  simp only [scalar,act,pair_cut]
  rw [sub_sub_sub_comm,pair_cut,pair_cut,sub_sub_sub_comm]

theorem pair_insert (A : SL2) (v : V) (i j : Fin 2) :
    pairAct A (fun a b => eps a b • v) i j = eps i j • v := by
  have k := (A⁻¹).property
  rw [Matrix.det_fin_two] at k
  fin_cases i <;> fin_cases j <;> norm_num [pairAct, Fin.sum_univ_two, eps]
  all_goals first | module | linear_combination (norm := module) k • v | linear_combination (norm := module) -k • v

theorem act_insert (A B : SL2) (v : V) : act A B (insert v) = insert v := by
  funext j i k l
  have p (b a : Fin 2) : pairAct B (insert v b a) k l = eps b a • (eps k l • v) := by
    have h : insert v b a = (fun c d => eps c d • (eps b a • v)) := by
      funext c d
      rw [insert,mul_comm,MulAction.mul_smul]
    rw [h,pair_insert,smul_comm]
  have t : (fun b a => pairAct B (insert v b a) k l) = fun b a => eps b a • eps k l • v :=
    funext fun b => funext fun a => p b a
  rw [act,t,pair_insert,insert,MulAction.mul_smul]

theorem act_add (A B : SL2) (x y : Four V) : act A B (x+y) = act A B x + act A B y := by
  funext j i k l
  simp only [act,pairAct,Pi.add_apply,smul_add,Finset.sum_add_distrib]

end AxialCurrent

#print axioms AxialCurrent.pair_cut
#print axioms AxialCurrent.scalar_act
#print axioms AxialCurrent.pair_insert
#print axioms AxialCurrent.act_insert
#print axioms AxialCurrent.act_add
