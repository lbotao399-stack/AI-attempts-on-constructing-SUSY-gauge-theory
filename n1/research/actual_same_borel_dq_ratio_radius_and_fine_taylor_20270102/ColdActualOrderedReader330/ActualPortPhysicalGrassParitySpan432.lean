import ActualPortPhysicalReflectLocalMixedPhase432
import ActualPortAuxContactNativeCore432
import ActualPortReflectionDegreePhase432
import ActualPortExteriorReflectionReversal432
/-! Explicit homogeneous parity span of finite exterior monomials.
The parity is from actual generator counts, not a claimed ordinary
commutativity. Used for reversing ordered mixed PRE fields. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1100000
variable {n:Type*}[Fintype n][LinearOrder n]

def actualPortPhysicalParitySpan432(p:Bool):Submodule ℂ (actualPortGrass432 n):=
  Submodule.span ℂ {O|∃w:List n,decide (w.length%2=1)=p ∧ O=actualPortGrassWord432 w}

theorem actualPortPhysicalGrassWordSwap432(l r:List n):
    actualPortGrassWord432 l*actualPortGrassWord432 r=
      (-1:ℂ)^(l.length*r.length) • (actualPortGrassWord432 r*actualPortGrassWord432 l):=by
  induction r with
  | nil=>simp [actualPortGrassWord432]
  | cons i r ih=>
    change actualPortGrassWord432 l*(actualPortGrassGen432 i*actualPortGrassWord432 r)=
      (-1:ℂ)^(l.length*(r.length+1)) • ((actualPortGrassGen432 i*actualPortGrassWord432 r)*actualPortGrassWord432 l)
    have hs:actualPortGrassWord432 l*actualPortGrassGen432 i=
        (-1:ℂ)^l.length • (actualPortGrassGen432 i*actualPortGrassWord432 l):=by
      exact actualPortAuxWordSwap432 i l
    rw [←mul_assoc,hs,smul_mul_assoc,mul_assoc,ih,mul_smul_comm,smul_smul,Nat.mul_add,Nat.mul_one,pow_add,
      ←mul_assoc (actualPortGrassGen432 i),mul_comm ((-1:ℂ)^l.length)]

def actualPortParitySwapScalar432(p q:Bool):ℂ:=if p=true∧q=true then -1 else 1

theorem actualPortPhysicalWordSwapScalar432(l r:List n):
    (-1:ℂ)^(l.length*r.length)=
      actualPortParitySwapScalar432 (decide (l.length%2=1)) (decide (r.length%2=1)):=by
  rw [actualPortNegOneDegree432]
  unfold actualPortParitySwapScalar432
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one l.length with hl|hl <;>
  rcases Nat.mod_two_eq_zero_or_one r.length with hr|hr <;> simp [hl,hr]

theorem actualPortPhysicalParitySpanSwap432(p q:Bool)(X Y:actualPortGrass432 n)
    (hx:X∈actualPortPhysicalParitySpan432 p)(hy:Y∈actualPortPhysicalParitySpan432 q):
    X*Y=actualPortParitySwapScalar432 p q • (Y*X):=by
  unfold actualPortPhysicalParitySpan432 at hx hy
  induction hx using Submodule.span_induction with
  | mem X hX=>
    rcases hX with ⟨l,hl,rfl⟩
    induction hy using Submodule.span_induction with
    | mem Y hY=>
      rcases hY with ⟨r,hr,rfl⟩
      rw [actualPortPhysicalGrassWordSwap432,actualPortPhysicalWordSwapScalar432,hl,hr]
    | zero=>simp
    | add x y hx hy ihx ihy=>simp [mul_add,add_mul,ihx,ihy,smul_add]
    | smul a x hx ih=>rw [mul_smul_comm,ih,smul_mul_assoc,smul_comm]
  | zero=>simp
  | add x y hx hy ihx ihy=>simp [add_mul,mul_add,ihx,ihy,smul_add]
  | smul a x hx ih=>rw [smul_mul_assoc,ih,mul_smul_comm,smul_comm]
end
end Paper
#print axioms Paper.actualPortPhysicalGrassWordSwap432
#print axioms Paper.actualPortPhysicalWordSwapScalar432
#print axioms Paper.actualPortPhysicalParitySpanSwap432
