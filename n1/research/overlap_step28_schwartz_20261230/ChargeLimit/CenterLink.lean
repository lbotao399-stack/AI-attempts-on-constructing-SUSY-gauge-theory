import ChargeLimit.CenterForce

/-! Both orientations and their signed average, with the complete
correction to the right of the ordered external word. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

def directed (r : Bool) (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) :=
  ∑ j, ∑ a, Clover.ori r • field r (wilsonFamily N β hc) (Equation.coarse r x j) a x α j U

def directedCross (r : Bool) (x : Lattice N) (α : Fin 4) (U : GaugeField (N*2))
    (X : Grassmann N) :=
  ∑ j, ∑ a, Clover.ori r • fieldCross r (Equation.coarse r x j) a x α j U X

def link (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4) : Mark N :=
  Equation.average (directed false β hc x α) (directed true β hc x α)

def linkCross (x : Lattice N) (α : Fin 4) (U : GaugeField (N*2)) (X : Grassmann N) :=
  (1/2:ℂ) • (directedCross false x α U X + directedCross true x α U X)

def remote (x : Lattice N) (A : Grassmann N) :=
  ∀ (s : Fin 4) (a : Fin 3), delta (x,s,a) (convertRaw N A) = 0

lemma directed_full (r : Bool) (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4)
    (A : Grassmann N) (hu : wilsonWeight β c U ≠ 0) (ha : remote x A) :
    convertRaw N (A * Equation.source r β hc x α U) =
      convertRaw N A * directed r β hc x α U + directedCross r x α U (convertRaw N A) := by
  simp only [Equation.source,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,directed,
    directedCross,← Finset.sum_add_distrib,← smul_add]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    congrArg (Clover.ori r • ·) (field_eq r (w:=wilsonFamily N β hc)
      (Equation.coarse r x j) a x α j A hu (fun s => ha s a))

theorem link_full (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4)
    (A : Grassmann N) (hu : wilsonWeight β c U ≠ 0) (ha : remote x A) :
    convertRaw N (A * Equation.linkRow β hc x α U) =
      convertRaw N A * link β hc x α U + linkCross x α U (convertRaw N A) := by
  simp only [Equation.linkRow,link,Equation.average,mul_smul_comm,mul_add,map_smul,
    map_add,directed_full _ β hc x α A hu ha,linkCross,smul_add]
  abel

end ChargeLimit.Center
