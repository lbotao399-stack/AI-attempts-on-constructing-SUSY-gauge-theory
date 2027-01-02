import ActualSameTagTranslation
/-! Pure translation of actual EvenIncX selected sums.
Candidate native proof, no proof receipt. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic Skye Precision Jet Scree
open YM.CF.Haro
variable {n:Side}(F:RegBudget n)(S:Finset (Hub n))(b:Bool)
def sameStackC : Op (Single n):=∑ i∈S,samePair b (F i 1)
/-- The original native representative change multiplies every entry by
the same real sign. Both equal tags see it; the quadratic phase is 1. -/
lemma twist_real_sign (U V:UNI (Single n))(z:ℂ)
    (h:U.val=z•V.val)(hz:star z*z=1)(D:Op (Single n)):
    twist U D=twist V D:=by
  rw [twist_formula,twist_formula,h,star_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,mul_comm z (star z),hz,one_smul]

lemma real_lag (t:Cover)(x y:Single n):
    star ((prepU (lagX t) 1 inert n).val x y)=(prepU (lagX t) 1 inert n).val x y:=by
  have h:=Levier.white_p true (lagX t) (1:UNI SpinIdx) n
  change whiten true (prepU (lagX t) 1 inert n)=prepU (lagX t) (whiten true (1:UNI SpinIdx)) inert n at h
  rw [show whiten true (1:UNI SpinIdx)=1 from by ext; simp [whiten]] at h
  exact congrArg (fun Q:UNI (Single n)=>Q.val x y) h

variable (s:liveB S)(g:Cred F S)
include s g
lemma sameStack_lag (t:Cover):
    twist (prepU (lagX t) 1 inert n) (sameStackC F S b)=sameStackC F S b:=by
  let A:=lagX t
  let k:=ray (N:=n) false A
  let V:=prepU (castX k) (1:UNI SpinIdx) (xtra k.charge) n
  have hsign:(prepU A 1 inert n).val=
      fee (periods n A.t-periods n (castX k).t)•V.val:=
    utu n false 1 A.s _ _ (wrap_lift _).symm
  have realV(x y:Single n):star (V.val x y)=V.val x y:=by
    change star (V.val x y)=_
    have h:=Levier.white_p true (castX k) (1:UNI SpinIdx) n
    rw [show whiten true (1:UNI SpinIdx)=1 from by ext; simp [whiten]] at h
    exact congrArg (fun Q:UNI (Single n)=>Q.val x y) h
  have hv(i:Hub n)(hi:i∈S):
      samePair b (F (moveHub k i) 1)=twist V (samePair b (F i 1)):=by
    rw [g k 1 (by change JetS 1 false false 1;exact calmSX) i hi]
    exact samePair_real b V realV _
  rw [twist_real_sign _ V _ hsign (by rw [fee_real,fee_one])]
  unfold sameStackC
  rw [map_sum,←s k,sum_image (pure_s k).injOn]
  exact sum_congr rfl fun i hi=>(hv i hi).symm

lemma sameStack_translation:SignedTranslation (sameStackC F S b):=by
  intro x y
  let A:=lagX (-natural x)
  have he:A.mills n x=0:=by unfold A;rw [lag_i,map_neg,nat_true];abel
  have H:=sameStack_lag F S b s g (-natural x)
  have hmat:=mate_v (sameStackC F S b) (sameStackC F S b) x A false 1 H y
      (tapH (sameStackC F S b) y) (by
        rw [he,show A.s.act y=y from by simp [A,lagX],zero_add]
        exact (wind_t 0 _ _).symm)
  exact hmat.trans (by
    change _ • twist _ _=_
    rw [show twoU 1 false=1 from Subtype.ext (Matrix.one_kronecker_one (α:=ℂ)),Fock.one_des]
    rfl)
end YM.CF.Haro.Charged
