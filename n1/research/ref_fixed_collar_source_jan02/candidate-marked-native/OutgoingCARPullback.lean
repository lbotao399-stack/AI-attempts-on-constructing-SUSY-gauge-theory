import YM.CF.Sedge.Fleet
import YM.CF.Fock.Quant
set_option autoImplicit false
noncomputable section
namespace YM.CF.Fock
open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n m : Type*} [Fintype n] [LinearOrder n] [Fintype m] [LinearOrder m]
variable (f : m↪n) (s : Finset n) (h : Deck f s)

/-- Exact all-state creation pullback through the actual signed hoist
and its adjoint. No occupied-sector relation of an input ket. -/
lemma pail_coat_create (v : Ket m) (x : Wave n) :
    acts (create v) (pailL f s x)=pailL f s (acts (create (coat f v)) x) := by
  rw [←basis_expand v]
  simp only [map_sum,map_smul,basis_shell,create_put,act_sum,act_smul]
  exact sum_congr rfl fun i _=>congrArg (fun y=>v.ofLp i • y) (petals f s h i x).symm

lemma pail_coat_remove (v : Ket m) (x : Wave n) :
    acts (remove v) (pailL f s x)=pailL f s (acts (remove (coat f v)) x) := by
  rw [←basis_expand v]
  unfold remove
  simp only [map_sum,map_smul,basis_shell,create_put,star_sum,star_smul,act_sum,act_smul]
  exact sum_congr rfl fun i _=>congrArg (fun y=>star (v.ofLp i) • y) (rootsL f s h i x).symm

variable (W V : Op n) (Z Zinv : Op m) (c z : ℂ)
def carTransfer (x : Wave n) : Wave m :=
  z • acts (quant Z) (c • pailL f s (acts (quant W) x))
include h
/-- Actual normalization scalars c,z appear unchanged on both
sides; no division by an overlap, nor even a nonzero premise on c,z. -/
lemma outgoing_create (hv : W*star V=1) (hz : Z*Zinv=1) (v : Ket m) (x : Wave n) :
    acts (create v) (carTransfer f s W Z c z x)=
      carTransfer f s W Z c z (acts (create (acts (star V) (coat f (acts Zinv v)))) x) := by
  unfold carTransfer
  simp only [map_smul,act_smul]
  congr 2
  have e : Z*Zinv=1 := hz
  have hv' : acts Z (acts Zinv v)=v := by rw [←act_mul,e,act_one]
  rw [←hv',←act_mul,←quant_create,act_mul,hv']
  rw [pail_coat_create f s h]
  have hw : acts W (acts (star V) (coat f (acts Zinv v)))=coat f (acts Zinv v) := by
    rw [←act_mul,hv,act_one]
  rw [←hw,←act_mul,←quant_create,act_mul,hw]

lemma outgoing_remove (v : Ket m) (x : Wave n) :
    acts (remove v) (carTransfer f s W Z c z x)=
      carTransfer f s W Z c z (acts (remove (acts (star W) (coat f (acts (star Z) v)))) x) := by
  unfold carTransfer
  simp only [map_smul,act_smul]
  congr 2
  rw [←act_mul,quant_ann,act_mul,pail_coat_remove f s h,←act_mul,quant_ann,act_mul]
end YM.CF.Fock
