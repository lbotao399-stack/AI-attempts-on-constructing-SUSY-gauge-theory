import ActualSameTagSilver
/-! Full equal-tag signed covariance on actual native paintR.
No mixed Thera.jazz projection; candidate. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic Skye Precision Jet Scree
open YM.CF.Haro
variable {I:Type*}[Fintype I][LinearOrder I]
def sameTurn (q r b:Bool)(U:UNI I)(F:Op I):Op I:=
    (seaK U r b).val * windX (q.xor r) F * (seaK U r b).valᵀ
-- The two real/complex tag arms of Prism.drawn are the very same seaK.
-- If r=true the old input tag is b xor r, not b.
lemma samePair_shape (q r b:Bool)(U:UNI I)(F:ribbon I):
    samePair b (paintR q r U F)=sameTurn q r b U (samePair (b.xor r) F):=by
  ext x y
  change Prism.portB _ _ _=_
  rw [Prism.drawn]
  have hh(a:Bool)(u:LeanV I→ℂ)(z:I):
      (∑ j:LeanV I,(Scree.spice U r).val (a,z) j*u j)=
      ∑ j:I,(seaK U r a).val z j*u (a.xor r,j):=by
    rw [Fintype.sum_prod_type,sum_eq_single (a.xor r)]
    · apply sum_congr rfl
      intro j _
      cases a <;> cases r <;> simp [Scree.spice,seaK,Scree.opBool,Pastry.closeV,jump_apply]
    · intro a' _ ha'
      apply sum_eq_zero
      intro i _
      cases a' <;> cases r <;> cases a <;>
        first | exfalso; exact ha' rfl | simp [Scree.spice,seaK,Scree.opBool,Pastry.closeV,jump_apply]
    · simp
  simp_rw [←Finset.mul_sum,hh]
  unfold sameTurn
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [Matrix.transpose_apply]
  change _=windX (q.xor r) (samePair _ F) i j*_
  cases q <;> cases r <;> simp [samePair,windX,cSignX] <;> ring

lemma sameTurn_phase (q r b:Bool)(U V:UNI I)(z:ℂ)
    (h:U.val=z•V.val)(hr:star z=z)(hs:z*z=1)(F:Op I):
    sameTurn q r b U F=sameTurn q r b V F:=by
  have hSea:(seaK U r b).val=z•(seaK V r b).val:=by
    cases r <;> cases b <;> simp [seaK,thread,ccU,Urn.filmG,h,hr,star_smul,smul_comm]
  unfold sameTurn
  rw [hSea,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs,one_smul]
end YM.CF.Haro.Charged
