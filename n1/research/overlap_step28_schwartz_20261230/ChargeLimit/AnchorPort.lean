import ChargeLimit.OneFieldSilent
import ChargeLimit.OneFieldScalarLimit
import ChargeLimit.BornResponse
import ChargeLimit.AnchorFrame

/-! Three actual entries of the countable test list. The transformation and the energy comparison use the same upper bilinear, spin and compact smearing. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily}

abbrev Location (B : TestFamily) (k : ℕ) := Σ n : ℕ, ↥(B.atRadius n) × Fin k

structure Port (B : TestFamily) where
  d : Location B 4
  a : Location B 2

namespace Port
variable (p : Port B) (V : Kinematics T)

def div : B.Insertion := ⟨p.d.1,p.d.2.1,.div p.d.2.2⟩
def single : B.Insertion := ⟨p.a.1,p.a.2.1,.single p.a.2.2 true⟩
def both : EnergyIndex B := ⟨p.a.1,p.a.2.1,.bilinear true,p.a.2.2,p.a.2.2⟩

def probe : Fin 3 → Clause B :=
  ![some (.inl p.div),some (.inl p.single),some (.inr p.both)]

def frame : Frame T.H where
  dS := divCurrent T 1 0 p.d.2.2 p.d.2.1 (vacuum V)
  dT := divCurrent T 0 1 p.d.2.2 p.d.2.1 (vacuum V)
  aS := evaluation V (actL 1 0 p.a.2.2 p.a.1 (.bilinear true) p.a.2.1)
  aT := evaluation V (actL 0 1 p.a.2.2 p.a.1 (.bilinear true) p.a.2.1)
  b := Born.response V p.a.2.2 p.a.2.1
  rS := evaluation V (actR 1 0 p.a.2.2 p.a.1 (.bilinear true) p.a.2.1)
  rT := evaluation V (actR 0 1 p.a.2.2 p.a.1 (.bilinear true) p.a.2.1)

lemma div_eq (x : Fit) :
    (divCurrent T (x 0) (x 1) p.d.2.2 p.d.2.1 (vacuum V) : T.H) = (p.frame V).div x := by
  rw [split_div T (x 0) (x 1)]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul]
  rfl

lemma act_eq (x : Fit) :
    (singleAt T (x 0) (x 1) p.a.2.2 p.a.1 true p.a.2.1 (vacuum V) : T.H) =
      (p.frame V).act x := by
  have he : singleAt T (x 0) (x 1) p.a.2.2 p.a.1 true p.a.2.1 (vacuum V) =
      domainEval V (actL (x 0) (x 1) p.a.2.2 p.a.1 (.bilinear true) p.a.2.1) :=
    (actL_eval (z:=x 0) (y:=x 1) V _ _ _ _).symm
  rw [he,domainEval_val,left_row (x 0) (x 1),map_add,map_smul,map_smul]
  rfl

lemma variation_eq (x : Fit) :
    (Moment.operator p.a.1 p.a.2.1 (x 0) (x 1) (x 2) 1 (.single p.a.2.2 true) T (vacuum V) : T.H) =
      (p.frame V).changeAt x := by
  simp only [Moment.operator,Moment.rhs,Pi.sub_apply,LinearMap.sub_apply,Submodule.coe_sub,
    p.act_eq V x,Frame.changeAt]
  congr 1
  simp [varied,frame,Born.response]

end Port

end ChargeLimit.Stability
