import PlusQuartet.Tail
import Mathlib.Algebra.FreeAlgebra

/-! LatticeGap.Fields and Xi.Nodes at 15d018f543736bd47ca6e6eeb91e0523fe97e8a9. The monoid algebra now wraps the coefficient map. No spin, physical power or denominator is changed. -/
namespace XuGap.ChiralSmear
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 MeasureTheory
open ChiralQuartet (slot unitRow)
variable {n : ℕ} [NeZero n] (U : Config n)
inductive Letter
  | curv (ds : List (Fin 4)) (ρ σ : Fin 4)
  | gluino (ds : List (Fin 4)) (α : Fin 4)
  deriving DecidableEq

/-- Twice the dimension. -/
def Letter.weight : Letter → ℕ
  | curv ds _ _ => 4 + 2 * ds.length
  | gluino ds _ => 3 + 2 * ds.length

/-- A factor with a color index. -/
abbrev Factor := Letter × Fin 3

/-- Polynomials in the factors. The order of the factors is kept. -/
abbrev Raw := FreeAlgebra ℂ Factor

/-- Words in the slots of the Majorana field, with coefficients. -/
abbrev Obs (n : ℕ) := FreeAlgebra ℂ (Slot n)

/-- The linear field `Σ_i f_i ψ_i`. -/
def row (f : Slot n → ℂ) : Obs n := ∑ i, f i • FreeAlgebra.ι ℂ i

/-- The Berezin integral with the weight `exp ½ψCDψ` of U01, on each word. -/
def berezin (U : Config n) (m : ℝ) : Obs n →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun l : FreeMonoid (Slot n) =>
      fieldWord U m l.toList.length fun j i => if i = l.toList.get j then 1 else 0) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap ∘ₗ
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)).toLinearMap

/-- The expectation of the regulator: gauge weight and Pfaffian over the one undivided vacuum. All
index sectors are summed. -/
def expect (β m : ℝ) (O : Config n → Obs n) : ℂ :=
  (∫ U, (gaugeDensity β U : ℂ) * berezin U m (O U) ∂linkMeasure n) / denominator (n := n) β m

/-- The centered covariant difference on a color triplet, in lattice units. -/
def colorDiff (U : Config n) (μ : Fin 4) (v : Site n → Fin 3 → ℂ) : Site n → Fin 3 → ℂ :=
  fun x a => (1 / 2 : ℂ) * ((∑ b, (adjColor (U (x, μ)) a b : ℂ) * v (advance x μ) b) -
    ∑ b, (adjColor (U (retreat x μ, μ)) b a : ℂ) * v (retreat x μ) b)

/-- The centered covariant difference on the gluino, as a matrix. It is the difference in the
Wilson operator of U01, with the antiperiodic seam. -/
def spinDiffs (U : Config n) (ds : List (Fin 4)) : Op n :=
  ds.foldr (fun μ M => wilsonDiff U μ * M) 1

/-- The value of a factor at a site, in lattice units. -/
def factorAt (U : Config n) (x : Site n) : Factor → Obs n
  | (.curv ds ρ σ, a) => algebraMap ℂ _
      (ds.foldr (colorDiff U) (fun y b => (curvatureCoord U y ρ σ b : ℂ)) x a)
  | (.gluino ds α, a) => row (spinDiffs U ds (x, α, a))

/-- The value in physical units: a factor of dimension `w` carries `a^{-w}`. -/
def polyAt (a : ℝ) (U : Config n) (x : Site n) : Raw →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ fun p => ((a ^ (-(p.1.weight : ℝ) / 2) : ℝ) : ℂ) • factorAt U x p

def plusRaw : Raw :=
  (1 / 2 : ℂ) • ∑ α, ∑ β, ∑ a : Fin 3,
    (XuGap.ActualFiniteSU2OverlapU01.chargeSpin *
      ((1 / 2 : ℂ) • (1 + XuGap.ActualFiniteSU2OverlapU01.gradingSpin))) α β •
      (FreeAlgebra.ι ℂ (Letter.gluino [] α, a) * FreeAlgebra.ι ℂ (Letter.gluino [] β, a))

end

/-! Evaluation of the unit, two-slot and four-slot monomials without commuting free generators. -/
section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 MeasureTheory
open ChiralQuartet (slot unitRow)
variable {n : ℕ} [NeZero n] (U : Config n)
local notation "J" => Site n × Fin 3
local notation "ψ" => FreeAlgebra.ι ℂ (X := Slot n)
local notation "A" => berezin U 0
variable (i j : Site n × Fin 3)

local notation "E" => FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)

omit [NeZero n] in
theorem single (l : Slot n) :
    E (ψ l) = MonoidAlgebra.single (FreeMonoid.of l) 1 := by
  change (FreeAlgebra.lift ℂ (fun x : Slot n =>
    MonoidAlgebra.of ℂ (FreeMonoid (Slot n)) (.of x))) (ψ l) = _
  rw [FreeAlgebra.lift_ι_apply,MonoidAlgebra.of_apply]

theorem evaluate (l : FreeMonoid (Slot n)) (p : Obs n)
    (h : E p = MonoidAlgebra.single l 1) :
    A p = fieldWord U 0 l.toList.length (fun j x => if x = l.toList.get j then 1 else 0) := by
  unfold berezin
  simp only [LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,h]
  rw [show (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap (MonoidAlgebra.single l (1:ℂ)) =
      Finsupp.single l 1 from rfl,Finsupp.linearCombination_single,one_smul]

theorem empty : A 1 = vacuum U 0 := by
  rw [evaluate U (1 : FreeMonoid (Slot n)) 1 (by rw [map_one]; rfl),← fieldWord_empty]
  congr 1
  funext i
  exact Fin.elim0 i

theorem two (s t : Fin 4) :
    A (ψ (slot i s) * ψ (slot i t)) = fieldWord U 0 2 ![unitRow i s,unitRow i t] := by
  rw [evaluate U (FreeMonoid.of (slot i s)*FreeMonoid.of (slot i t)) _
    (by rw [map_mul,single,single,MonoidAlgebra.single_mul_single,one_mul])]
  congr 1
  funext k x
  change Fin 2 at k
  fin_cases k <;> simp [unitRow,Pi.single_apply,FreeMonoid.toList_mul]

theorem four (s t u v : Fin 4) :
    A (ψ (slot i s)*ψ (slot i t)*(ψ (slot j u)*ψ (slot j v))) =
      fieldWord U 0 4 ![unitRow i s,unitRow i t,unitRow j u,unitRow j v] := by
  rw [evaluate U (FreeMonoid.of (slot i s)*FreeMonoid.of (slot i t)*
    (FreeMonoid.of (slot j u)*FreeMonoid.of (slot j v))) _
    (by simp only [map_mul,single,MonoidAlgebra.single_mul_single,one_mul])]
  congr 1
  funext k x
  change Fin 4 at k
  fin_cases k <;> simp [unitRow,Pi.single_apply,FreeMonoid.toList_mul]

end

/-! The two antisymmetric spin orders give the same ordered field after the Berezin reading. Both charge factors retain their half. -/
section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 MeasureTheory
open ChiralQuartet (slot unitRow)
variable {n : ℕ} [NeZero n] (U : Config n)
local notation "J" => Site n × Fin 3
local notation "ψ" => FreeAlgebra.ι ℂ (X := Slot n)
local notation "A" => berezin U 0
variable (i j : Site n × Fin 3)

open OriginalMeasure (alternatingWord alternating_apply)

theorem transposition {k : ℕ} (f : Fin k → Slot n → ℂ) (s t : Fin k) (e : s ≠ t) :
    fieldWord U 0 k (f ∘ Equiv.swap s t) = -fieldWord U 0 k f := by
  letI := OriginalMeasure.slot_nonzero n
  have h := (alternatingWord (orderedMatrix (majoranaMatrix U 0)) k).map_swap
    (fun j i => f j ((slotOrder n).symm i)) e
  exact h

theorem swap_two (x y : Slot n → ℂ) :
    fieldWord U 0 2 ![y,x] = -fieldWord U 0 2 ![x,y] := by
  rw [← transposition U _ 0 1 (by decide)]
  congr 1
  funext s
  fin_cases s <;> rfl

theorem swap_left (x y u v : Slot n → ℂ) :
    fieldWord U 0 4 ![y,x,u,v] = -fieldWord U 0 4 ![x,y,u,v] := by
  rw [← transposition U _ 0 1 (by decide)]
  congr 1
  funext s
  fin_cases s <;> rfl

theorem swap_right (x y u v : Slot n → ℂ) :
    fieldWord U 0 4 ![x,y,v,u] = -fieldWord U 0 4 ![x,y,u,v] := by
  rw [← transposition U _ 2 3 (by decide)]
  congr 1
  funext s
  fin_cases s <;> rfl

omit [NeZero n] in
def chargePair (x : Site n × Fin 3) : Obs n :=
  (1/2:ℂ) • (ψ (slot x 1) * ψ (slot x 0) - ψ (slot x 0) * ψ (slot x 1))

theorem read_pair :
    A (chargePair i) = fieldWord U 0 2 ![unitRow i 1,unitRow i 0] := by
  rw [chargePair,map_smul,map_sub,two,two,swap_two U (unitRow i 1),smul_eq_mul]
  ring

theorem read_quartet :
    A (chargePair i * chargePair j) =
    fieldWord U 0 4 ![unitRow i 1,unitRow i 0,unitRow j 1,unitRow j 0] := by
  simp only [chargePair,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,map_smul,map_sub,
    four,smul_eq_mul]
  rw [swap_left U (unitRow i 1) (unitRow i 0),swap_left U (unitRow i 1) (unitRow i 0),
    swap_right U _ _ (unitRow j 1) (unitRow j 0)]
  ring

theorem centered :
    A ((chargePair i - 1) * (chargePair j - 1)) = ChiralQuartet.observed U i j := by
  rw [sub_mul,mul_sub,mul_one,one_mul,map_sub,map_sub,map_sub,read_pair,read_pair,empty,read_quartet]
  unfold ChiralQuartet.observed
  change _ = fieldWord U 0 4 _ - fieldWord U 0 2 _ - fieldWord U 0 2 _ + vacuum U 0
  abel

end

end
end XuGap.ChiralSmear
#print axioms XuGap.ChiralSmear.Letter
#print axioms XuGap.ChiralSmear.Letter.weight
#print axioms XuGap.ChiralSmear.Factor
#print axioms XuGap.ChiralSmear.Raw
#print axioms XuGap.ChiralSmear.Obs
#print axioms XuGap.ChiralSmear.row
#print axioms XuGap.ChiralSmear.berezin
#print axioms XuGap.ChiralSmear.expect
#print axioms XuGap.ChiralSmear.colorDiff
#print axioms XuGap.ChiralSmear.spinDiffs
#print axioms XuGap.ChiralSmear.factorAt
#print axioms XuGap.ChiralSmear.polyAt
#print axioms XuGap.ChiralSmear.plusRaw
#print axioms XuGap.ChiralSmear.single
#print axioms XuGap.ChiralSmear.evaluate
#print axioms XuGap.ChiralSmear.empty
#print axioms XuGap.ChiralSmear.two
#print axioms XuGap.ChiralSmear.four
#print axioms XuGap.ChiralSmear.transposition
#print axioms XuGap.ChiralSmear.swap_two
#print axioms XuGap.ChiralSmear.swap_left
#print axioms XuGap.ChiralSmear.swap_right
#print axioms XuGap.ChiralSmear.chargePair
#print axioms XuGap.ChiralSmear.read_pair
#print axioms XuGap.ChiralSmear.read_quartet
#print axioms XuGap.ChiralSmear.centered
