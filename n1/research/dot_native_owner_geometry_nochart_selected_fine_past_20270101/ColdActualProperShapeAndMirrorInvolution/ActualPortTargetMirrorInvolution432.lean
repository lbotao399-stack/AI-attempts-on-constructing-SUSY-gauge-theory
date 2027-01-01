import ActualPortTargetMirrorGeometry432
import ActualPortTargetMirrorSpinTable432
import ActualPortGrassmannCreation432
/-! Literal target IsMirror counterpart in the exact native physical
exterior basis: anti-linear, reversing and true −Cγ₃ generator map.
Its square is identity (different from degree parity involution).
No assumption of old physical source/target adjoint equality. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]

structure actualPortTargetIsMirror432 (θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))):Prop where
  add : ∀x y,θ (x+y)=θ x+θ y
  smul : ∀(z:ℂ) x,θ (z•x)=star z•θ x
  one : θ 1=1
  mul : ∀x y,θ (x*y)=θ y*θ x
  gluino : ∀ (x:Site N)(b:SpinIdx)(a:Fin 3),
    θ (actualPortGrassGen432 (x,b,a))=
      ∑d:SpinIdx,actualPortTargetMirrorSpin432 d b •
        actualPortGrassGen432 (Function.update x 3 (-1-x 3),d,a)

variable {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}

theorem actualPortTargetMirrorSiteSquare432(x:Site N):
    Function.update (Function.update x 3 (-1-x 3)) 3
      (-1-(Function.update x 3 (-1-x 3)) 3)=x:=by
  ext a
  by_cases h:a=3
  · subst a; simp <;> abel
  · simp [Function.update_of_ne h,h]

theorem actualPortTargetMirrorZero432(h:actualPortTargetIsMirror432 θ):θ 0=0:=by
  simpa using h.smul 0 (1:actualPortGrass432 (Tx N (Fin 3)))

theorem actualPortTargetMirrorSum432(h:actualPortTargetIsMirror432 θ)
    {ι:Type*}(s:Finset ι)(f:ι→actualPortGrass432 (Tx N (Fin 3))):
    θ (∑i∈s,f i)=∑i∈s,θ (f i):=by
  induction s using Finset.induction_on with
  | empty=>simp [actualPortTargetMirrorZero432 h]
  | @insert a s ha ih=>simp [Finset.sum_insert,ha,h.add,ih]

theorem actualPortTargetMirrorGenSquare432(h:actualPortTargetIsMirror432 θ)
    (x:Site N)(b:SpinIdx)(a:Fin 3):
    θ (θ (actualPortGrassGen432 (x,b,a)))=actualPortGrassGen432 (x,b,a):=by
  rw [h.gluino,actualPortTargetMirrorSum432 h]
  simp only [h.smul,h.gluino,actualPortTargetMirrorSiteSquare432,Finset.smul_sum,smul_smul]
  fin_cases b <;> simp [actualPortTargetMirrorSpinTable432,Fin.sum_univ_four]

theorem actualPortTargetMirrorSquare432(h:actualPortTargetIsMirror432 θ)
    (O:actualPortGrass432 (Tx N (Fin 3))):θ (θ O)=O:=by
  induction O using ExteriorAlgebra.induction with
  | algebraMap z =>
    rw [show algebraMap ℂ (actualPortGrass432 (Tx N (Fin 3))) z=z • (1:actualPortGrass432 (Tx N (Fin 3))) by simp [Algebra.smul_def],
      h.smul,h.smul,h.one,star_star,h.one]
  | ι v =>
    have hv:v=∑i:Tx N (Fin 3),v i • (Pi.single i 1:Tx N (Fin 3)→ℂ):=by
      ext i
      simp [Pi.single_apply]
    rw [hv,map_sum,actualPortTargetMirrorSum432 h,actualPortTargetMirrorSum432 h]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [map_smul,h.smul,star_star]
    have he:ExteriorAlgebra.ι ℂ (Pi.single i (1:ℂ))=actualPortGrassGen432 i:=by
      unfold actualPortGrassGen432
      congr 1
      funext p
      by_cases hp:p=i <;> simp [Pi.single_apply,hp]
    rw [he]
    rcases i with ⟨x,b,a⟩
    rw [actualPortTargetMirrorGenSquare432 h]
  | mul x y hx hy=>rw [h.mul,h.mul,hx,hy]
  | add x y hx hy=>rw [h.add,h.add,hx,hy]

theorem actualPortTargetMirrorLinksSquare432 (i:Axis)(V:TargetNativeGaugeField (N*2)):
    actualPortTargetMirrorLinks432 i (actualPortTargetMirrorLinks432 i V)=V:=by
  let U:YM.CF.Lat.Bkg (YM.CF.Cube.More N):=fun e=>actualPortSU2MatrixEquiv432.symm (V e)
  have hU:actualPortNativeGaugeField432 U=V:=by
    funext e
    exact actualPortSU2MatrixEquiv432.apply_symm_apply (V e)
  rw [←hU,←actualPortTargetMirrorLinksExact432,←actualPortTargetMirrorLinksExact432,YM.CF.Fixed.square_reflConfig]
end
end Paper
#print axioms Paper.actualPortTargetMirrorSiteSquare432
#print axioms Paper.actualPortTargetMirrorGenSquare432
#print axioms Paper.actualPortTargetMirrorSquare432
#print axioms Paper.actualPortTargetMirrorLinksSquare432
