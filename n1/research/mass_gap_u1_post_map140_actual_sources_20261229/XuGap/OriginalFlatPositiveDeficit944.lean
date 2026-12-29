import XuGap.OriginalFlatDoubledResponse944

/-! Literal November (8.26),(8.30): same actual flat dual T and
response A0, same modified metrics and complementary form columns.
No separate fitted deficit or positivity off the real flat fibre. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {U V F C U3 V3:Type*} [Fintype U] [Fintype V] [Fintype F] [Fintype C]
  [Fintype U3] [Fintype V3] [DecidableEq V] [DecidableEq U] [DecidableEq C]

def originalFlatDeficit944 (Hi:Matrix U U ℂ) (H0i:Matrix V V ℂ)
    (T:Matrix U V ℂ) (d0:Matrix V C ℂ) (κi:ℂ):Matrix V V ℂ :=
  H0i-Tᴴ*Hi*T-κi • (d0*d0ᴴ)

omit [Fintype U3] [Fintype V3] [DecidableEq U] in
theorem originalFlatDeficitClosed944
    (H Hi:Matrix U U ℂ) (H0 H0i:Matrix V V ℂ)
    (T:Matrix U V ℂ) (d:Matrix U F ℂ) (d0:Matrix V C ℂ)
    (Q:Matrix C F ℂ) (A0:Matrix F C ℂ) (K0:Matrix C C ℂ) (κi:ℂ)
    (h0:H0i*H0=1) (hHi:Hi*(H*d)=d)
    (hT:T*(H0*d0)=H*d*A0) (hAdj:Tᴴ*d=d0*Q)
    (hK0:d0ᴴ*(H0*d0)=K0) (hQ:Q*A0=1-κi • K0):
    originalFlatDeficit944 Hi H0i T d0 κi*(H0*d0)=0:=by
  unfold originalFlatDeficit944
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul]
  have h1:H0i*(H0*d0)=d0:=by rw [←Matrix.mul_assoc,h0,Matrix.one_mul]
  have h2:Tᴴ*Hi*T*(H0*d0)=d0*(Q*A0):=by
    calc
      _=Tᴴ*(Hi*(T*(H0*d0))):=by simp only [Matrix.mul_assoc]
      _=Tᴴ*(Hi*(H*d*A0)):=by rw [hT]
      _=Tᴴ*(Hi*(H*d)*A0):=by simp only [Matrix.mul_assoc]
      _=Tᴴ*(d*A0):=by rw [hHi]
      _=d0*(Q*A0):=by rw [←Matrix.mul_assoc,hAdj,Matrix.mul_assoc]
  have h3:d0*d0ᴴ*(H0*d0)=d0*K0:=by rw [Matrix.mul_assoc,hK0]
  rw [h1,h2,h3,hQ,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]
  abel

omit [Fintype F] [DecidableEq U] [DecidableEq V] [DecidableEq C] in
theorem originalFlatDeficitModification944
    (Hi:Matrix U U ℂ) (H0i:Matrix V V ℂ)
    (T:Matrix U V ℂ) (d0:Matrix V C ℂ)
    (e:Matrix U3 U ℂ) (e0:Matrix V3 V ℂ) (κi ζ ζ0:ℂ)
    (hHi:Hiᴴ=Hi) (hH0i:H0iᴴ=H0i):
    originalFlatDeficit944 (Hi+ζ • (Hi*eᴴ*e*Hi))
      (H0i+ζ0 • (H0i*e0ᴴ*e0*H0i)) T d0 κi=
      originalFlatDeficit944 Hi H0i T d0 κi+
      ζ0 • ((e0*H0i)ᴴ*(e0*H0i))-
      ζ • ((e*Hi*T)ᴴ*(e*Hi*T)):=by
  unfold originalFlatDeficit944
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.conjTranspose_mul,hHi,hH0i]
  simp only [Matrix.mul_assoc]
  abel

omit [Fintype U] [Fintype V] [Fintype F] [Fintype C] [Fintype U3] [Fintype V3]
  [DecidableEq V] [DecidableEq U] [DecidableEq C] in
theorem originalFlatPositiveCompletionPrice944 (C1 C2 ζ ζ0 L a b z:ℝ)
    (_hC1:0≤C1) (_hC2:0≤C2) (hζ:0≤ζ) (hL:0<L)
    (ha:0≤a) (hb:b≤C2/L^2*a) (hz: -C1*a≤z)
    (hζ0:C1+2≤ζ0) (hstep:ζ*C2≤L^2):
    a≤z+ζ0*a-ζ*b:=by
  have hq:ζ*C2/L^2≤1:=(div_le_one (by positivity)).2 hstep
  have hh:=mul_le_mul_of_nonneg_left hb hζ
  have hq' :=mul_le_mul_of_nonneg_right hq ha
  nlinarith [show ζ*(C2/L^2*a)=(ζ*C2/L^2)*a by ring]

#print axioms originalFlatDeficitClosed944
#print axioms originalFlatDeficitModification944
#print axioms originalFlatPositiveCompletionPrice944
end
end XuGap
