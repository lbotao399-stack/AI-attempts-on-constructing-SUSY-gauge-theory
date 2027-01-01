import WeightTurn.Plaquette
import WeightTurn.Free

/-! A free radial solution detecting the actual new input at weight eight. The witness has one constant Abelian field strength. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

def vector (μ : Fin 4) (x : R4) : Fin 3 → ℝ :=
  fun a => if a = 0 then (if μ = 1 then x 0 else if μ = 0 then -x 1 else 0) else 0

def potentialLine (μ : Fin 4) : R4 →L[ℝ] Fin 3 → ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := vector μ
    map_add' := by intros;ext; simp only [vector,Pi.add_apply]; split_ifs <;> abel
    map_smul' := by intros;ext; simp only [vector,Pi.smul_apply,RingHom.id_apply]; split_ifs <;> simp }

def line : Smooth where
  A := vector
  A_smooth μ := (potentialLine μ).contDiff
  size := 2
  ψ _ _ _ _ := 0
  ψ_smooth _ _ := contDiff_const

theorem derivativeLine (μ ν : Fin 4) (x : R4) :
    partialD μ (line.A ν) x = vector ν (Pi.single μ 1) :=
  congrArg (fun f : R4 →L[ℝ] (Fin 3 → ℝ) => f (Pi.single μ 1))
    ((potentialLine ν).hasFDerivAt (x := x)).fderiv

theorem freeLine : line.Free where
  radial x a := by
    by_cases ha : a = 0
    · simp [Fin.sum_univ_four,line,vector,ha]
      ring
    · simp [line,vector,ha]
  maxwell ν x := by simp only [derivativeLine]; simp [partialD]
  dirac k α x := by simp [line,partialD]

def complexLine (μ : Fin 4) : R4 →L[ℝ] Fin 3 → ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := line.pot μ
    map_add' := by intros;ext1; simp [Smooth.pot,line,vector]; split_ifs <;> simp [add_comm]
    map_smul' := by intros;ext1; simp [Smooth.pot,line,vector,Complex.real_smul]; split_ifs <;> simp }

theorem derivativePot (μ ν : Fin 4) (x : R4) :
    partialD μ (line.pot ν) x = line.pot ν (Pi.single μ 1) :=
  congrArg (fun f : R4 →L[ℝ] (Fin 3 → ℂ) => f (Pi.single μ 1))
    ((complexLine ν).hasFDerivAt (x := x)).fderiv

end WeightTurn

#print axioms WeightTurn.derivativeLine
#print axioms WeightTurn.freeLine
#print axioms WeightTurn.derivativePot
