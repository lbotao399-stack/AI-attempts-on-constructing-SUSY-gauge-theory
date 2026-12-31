import ChargeLimit.CenterHit
import ChargeLimit.EquationErase

/-! The odd factor stays at the root and on the right in each actual
oriented link equation. The cross term is independent of the Wilson score. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

def diff (r : Bool) (e : Edge N) (a : Fin 3) (U : GaugeField (N*2)) :=
  Equation.dirac r (opposite N) (fermionLinks U) e a

def field (r : Bool) (w : Weight N) (e : Edge N) (a : Fin 3)
    (x : Lattice N) (α j : Fin 4) (U : GaugeField (N*2)) :=
  ∑ s, gamma j α s • hit (Equation.score r w e a U) (diff r e a U) (x,s,a)

def fieldCross (r : Bool) (e : Edge N) (a : Fin 3) (x : Lattice N) (α j : Fin 4)
    (U : GaugeField (N*2)) (X : Grassmann N) :=
  ∑ s, gamma j α s • extra (diff r e a U) (x,s,a) X

theorem field_eq (r : Bool) {w : Weight N} (e : Edge N) (a : Fin 3)
    (x : Lattice N) (α j : Fin 4) (A : Grassmann N) (hu : w.density U ≠ 0)
    (ha : ∀ s : Fin 4, delta (x,s,a) (convertRaw N A) = 0) :
    convertRaw N (A * (-Equation.force r (opposite N) w e a U * turnField x α j a)) =
      convertRaw N A * field r w e a x α j U + fieldCross r e a x α j U (convertRaw N A) := by
  have hk : (C N * diff r e a U)ᵀ = -(C N * diff r e a U) :=
    Equation.kernel_skew r (opposite N) e a hu
  have he : Equation.kernel r (opposite N) e a U = C N * diff r e a U := rfl
  simp only [turnField,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,field,fieldCross,
    ← Finset.sum_add_distrib,← smul_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Equation.force,he,hit_away _ hk _ _ (ha s)]

end ChargeLimit.Center
