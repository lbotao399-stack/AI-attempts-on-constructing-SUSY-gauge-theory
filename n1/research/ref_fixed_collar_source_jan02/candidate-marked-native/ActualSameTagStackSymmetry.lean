import ActualSameTagMassLaurent
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic Skye Precision Jet Scree
open YM.CF.Haro
variable {n:Side}(F:RegBudget n)(S:Finset (Hub n))(s:liveB S)(g:Cred F S)
lemma sameTurn_sum {I:Type*}[Fintype I][DecidableEq I]{ι:Type*}(q r b:Bool)
    (U:UNI I)(Z:Finset ι)(W:ι→Op I):
    sameTurn q r b U (∑ i∈Z,W i)=∑ i∈Z,sameTurn q r b U (W i):=by
  unfold sameTurn
  rw [win_sum,Matrix.mul_sum,Matrix.sum_mul]
include s g
lemma sameStack_shape(A:Shape)(q b:Bool)(U:UNI SpinIdx)(h:JetS A.s q (detX A.s) U):
    sameStackC F S b=
      sameTurn q (detX A.s) b (prepU A U (xtra q) n)
        (sameStackC F S (b.xor detX A.s)):=by
  let k:=ray (N:=n) q A
  let V:=prepU (castX k) U (xtra k.charge) n
  have hsign:(prepU A U (xtra q) n).val=
      fee (periods n A.t-periods n (castX k).t)•V.val:=
    utu n q U A.s _ _ (wrap_lift _).symm
  have he:∑ i∈S,samePair b (F (moveHub k i) 1)=sameStackC F S b:=by
    unfold sameStackC
    rw [←sum_image (pure_s k).injOn,s k]
  have hp(i:Hub n)(hi:i∈S):samePair b (F (moveHub k i) 1)=
      sameTurn q (detX A.s) b V (samePair (b.xor detX A.s) (F i 1)):=by
    rw [g k U h i hi,samePair_shape]
    rfl
  rw [←he,sum_congr rfl hp,←sameTurn_sum]
  unfold sameStackC
  exact (sameTurn_phase _ _ _ _ _ _ hsign (fee_real _) (fee_one _) _).symm

section PairBlock
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
lemma tap_pair(q:Bool)(X:Op (A×B))(π:Equiv.Perm A)(Y:A→Op B)(i j:A):
    Scroll.tap (jump π Y * windX q X * (jump π Y)ᵀ) i j=
      Y i * windX q (Scroll.tap X (π i) (π j)) * (Y j)ᵀ:=by
  have ht(Z:Op (A×B))(i j:A):Scroll.tap Zᵀ i j=(Scroll.tap Z j i)ᵀ:=rfl
  rw [←Matrix.transpose_transpose (jump π Y*windX q X),
      ←Matrix.transpose_mul,ht,Scroll.tap_sum,Matrix.transpose_mul,
      Matrix.transpose_transpose,ht,Matrix.transpose_transpose,Scroll.tap_sum,Scroll.tap_w]
  rw [Matrix.mul_assoc]
end PairBlock
end YM.CF.Haro.Charged
