import ChargeLimit.TailPoints

/-! Count a shell of the actual periodic max-distance by its unique
minimal representatives. Include all twelve spin-color components. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

def shell (x : Lattice N) (d : ℕ) : Finset (Component N) :=
  Finset.univ.filter fun p => distance p.1 x = d

lemma coord (y x : Lattice N) (i : Fin 4) :
    ((y-x) i).valMinAbs.natAbs ≤ distance y x :=
  Finset.le_sup (f:=fun j => ((y-x) j).valMinAbs.natAbs) (Finset.mem_univ i)

variable {x : Lattice N} {d : ℕ}

def code (p : ↥(shell x d)) : (Fin 4 → Fin (2*d+1)) × Fin 4 × Fin 3 :=
  (fun i => ⟨(((p.val.1-x) i).valMinAbs + (d:ℤ)).toNat,by
    have k := (coord p.val.1 x i).trans (Finset.mem_filter.mp p.property).2.le
    omega⟩,p.val.2)

lemma recover (p : ↥(shell x d)) (i : Fin 4) :
    (((code p).1 i).val:ℤ) = ((p.val.1-x) i).valMinAbs + (d:ℤ) := by
  have k := (coord p.val.1 x i).trans (Finset.mem_filter.mp p.property).2.le
  exact Int.toNat_of_nonneg (by omega)

lemma injection (x : Lattice N) (d : ℕ) : Function.Injective (code (x:=x) (d:=d)) := by
  intro p q e
  apply Subtype.ext
  have b := congrArg Prod.snd e
  refine Prod.ext ?_ b
  suffices p.val.1-x = q.val.1-x from sub_left_inj.mp this
  funext i
  have k := (recover p i).symm.trans (by rw [e,recover])
  rw [← ZMod.coe_valMinAbs ((p.val.1-x) i),← ZMod.coe_valMinAbs ((q.val.1-x) i),
    add_right_cancel k]

theorem shell_card (x : Lattice N) (d : ℕ) :
    (shell x d).card ≤ (2*d+1)^4 * 12 := by
  have h := Fintype.card_le_of_injective _ (injection x d)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using! h

end ChargeLimit.Tail
