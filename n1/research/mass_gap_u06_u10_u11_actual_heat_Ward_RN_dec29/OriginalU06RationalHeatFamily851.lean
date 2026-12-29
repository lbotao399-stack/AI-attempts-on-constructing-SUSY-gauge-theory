import XuGap.OriginalU06HeatFamily851
import Mathlib.Algebra.Order.Archimedean.Basic
namespace XuGap.NativeSchwartz
noncomputable section
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)

def originalU06HeatOp851 (s:ℝ):H→L[ℂ]H:=S.read (originalWordHeatSymbol851 s)

theorem originalU06HeatOp_add851 {r s:ℝ} (hr:0≤r) (hs:0≤s):
    originalU06HeatOp851 S (r+s)=originalU06HeatOp851 S r*originalU06HeatOp851 S s := by
  unfold originalU06HeatOp851
  rw [←S.mul (originalWordHeatBounded851 hr) (originalWordHeatBounded851 hs)]
  congr 1
  funext p
  simp only [originalWordHeatSymbol851,←Complex.ofReal_mul,←Real.exp_add]
  congr 2
  ring

theorem originalU06HeatOp_norm851 {r:ℝ} (hr:0≤r):‖originalU06HeatOp851 S r‖≤1:=
  S.cost (originalWordHeatBounded851 hr) 1 (originalWordHeatUnit851 hr)

variable (B:ℚ→H→L[ℂ]H)
 (hComp:∀ r t:ℚ,0<r → r≤t →
   B t=originalU06HeatOp851 S ((t:ℝ)-(r:ℝ))*B r*originalU06HeatOp851 S ((t:ℝ)-(r:ℝ)))

include hComp in
theorem originalU06RationalHeat_compare851 {r t:ℚ} {s:ℝ}
    (hr:0<r) (ht:0<t) (hrs:(r:ℝ)≤s) (hts:(t:ℝ)≤s):
    originalU06HeatOp851 S (s-r)*B r*originalU06HeatOp851 S (s-r)=
      originalU06HeatOp851 S (s-t)*B t*originalU06HeatOp851 S (s-t) := by
  rcases le_total r t with hrt|htr
  · have h1:0≤(t:ℝ)-(r:ℝ):=sub_nonneg.mpr (by exact_mod_cast hrt)
    have h2:0≤s-(t:ℝ):=sub_nonneg.mpr hts
    have hA:=originalU06HeatOp_add851 S h2 h1
    have hB:=originalU06HeatOp_add851 S h1 h2
    rw [show s-(t:ℝ)+((t:ℝ)-(r:ℝ))=s-r by ring] at hA
    rw [show (t:ℝ)-(r:ℝ)+(s-(t:ℝ))=s-r by ring] at hB
    rw [hComp r t hr hrt]
    calc
      _=(originalU06HeatOp851 S (s-t)*originalU06HeatOp851 S ((t:ℝ)-r))*B r*
        (originalU06HeatOp851 S ((t:ℝ)-r)*originalU06HeatOp851 S (s-t)):=
          congrArg₂ (fun X Y:H→L[ℂ]H=>X*B r*Y) hA hB
      _=_:=by simp only [mul_assoc]
  · have h1:0≤(r:ℝ)-(t:ℝ):=sub_nonneg.mpr (by exact_mod_cast htr)
    have h2:0≤s-(r:ℝ):=sub_nonneg.mpr hrs
    have hA:=originalU06HeatOp_add851 S h2 h1
    have hB:=originalU06HeatOp_add851 S h1 h2
    rw [show s-(r:ℝ)+((r:ℝ)-(t:ℝ))=s-t by ring] at hA
    rw [show (r:ℝ)-(t:ℝ)+(s-(r:ℝ))=s-t by ring] at hB
    rw [hComp t r ht htr]
    calc
      _=(originalU06HeatOp851 S (s-r)*originalU06HeatOp851 S ((r:ℝ)-t))*B t*
        (originalU06HeatOp851 S ((r:ℝ)-t)*originalU06HeatOp851 S (s-r)):=by simp only [mul_assoc]
      _=_:=(congrArg₂ (fun X Y:H→L[ℂ]H=>X*B t*Y) hA hB).symm

def originalU06RatHeatTime851 (s:ℝ) (hs:0<s):ℚ :=
  (exists_rat_btwn (show s/2<s by linarith)).choose
theorem originalU06RatHeatTime_spec851 (s:ℝ) (hs:0<s):
    s/2<(originalU06RatHeatTime851 s hs:ℝ) ∧ (originalU06RatHeatTime851 s hs:ℝ)<s :=
  (exists_rat_btwn (show s/2<s by linarith)).choose_spec

def originalU06RationalHeat851 (s:ℝ):H→L[ℂ]H :=
  if hs:0<s then
    originalU06HeatOp851 S (s-originalU06RatHeatTime851 s hs)*
      B (originalU06RatHeatTime851 s hs)*
      originalU06HeatOp851 S (s-originalU06RatHeatTime851 s hs)
  else 0

include hComp in
theorem originalU06RationalHeat_read851 {s:ℝ} (hs:0<s)
    (r:ℚ) (hr:0<r) (hrs:(r:ℝ)≤s):
    originalU06RationalHeat851 S B s=
      originalU06HeatOp851 S (s-r)*B r*originalU06HeatOp851 S (s-r) := by
  rw [originalU06RationalHeat851,dif_pos hs]
  have he:=originalU06RatHeatTime_spec851 s hs
  apply originalU06RationalHeat_compare851 S B hComp _ hr he.2.le hrs
  exact_mod_cast (show (0:ℝ)<(originalU06RatHeatTime851 s hs:ℝ) by linarith [he.1])

include hComp in
theorem originalU06RationalHeat_compat851 {s t:ℝ} (hs:0<s) (ht:0≤t):
    originalU06RationalHeat851 S B (s+t)=
      originalU06HeatOp851 S t*originalU06RationalHeat851 S B s*originalU06HeatOp851 S t := by
  let r:=originalU06RatHeatTime851 s hs
  have hr:=originalU06RatHeatTime_spec851 s hs
  have hr0:0<r:=by exact_mod_cast (show (0:ℝ)<(r:ℝ) by unfold r;linarith [hr.1])
  have hrs:(r:ℝ)≤s:=hr.2.le
  rw [originalU06RationalHeat_read851 S B hComp (by positivity :0<s+t) r hr0 (by linarith),
    originalU06RationalHeat_read851 S B hComp hs r hr0 hrs]
  have h1:=originalU06HeatOp_add851 S ht (sub_nonneg.mpr hrs)
  have h2:=originalU06HeatOp_add851 S (sub_nonneg.mpr hrs) ht
  rw [show t+(s-(r:ℝ))=s+t-r by ring] at h1
  rw [show s-(r:ℝ)+t=s+t-r by ring] at h2
  calc
    _= (originalU06HeatOp851 S t*originalU06HeatOp851 S (s-r))*B r*
        (originalU06HeatOp851 S (s-r)*originalU06HeatOp851 S t):=congrArg₂ (fun X Y:H→L[ℂ]H=>X*B r*Y) h1 h2
    _=_:=by simp only [mul_assoc]

variable (d:ℕ) (C:ℝ) (hC:0≤C)
 (hBound:∀ r:ℚ,0<r → r≤1 →‖B r‖≤C*((r:ℝ)⁻¹)^d)
include hComp hC hBound in
theorem originalU06RationalHeat_bound851 {s:ℝ} (hs:0<s) (hle:s≤1):
    ‖originalU06RationalHeat851 S B s‖≤(C*2^d)*s⁻¹^d := by
  let r:=originalU06RatHeatTime851 s hs
  have hr:=originalU06RatHeatTime_spec851 s hs
  have hrR:0<(r:ℝ):=by unfold r;linarith [hr.1]
  have hr0:0<r:=by exact_mod_cast hrR
  have hrs:(r:ℝ)≤s:=hr.2.le
  have hrl:r≤1:=by exact_mod_cast (hrs.trans hle)
  have hhalf:s≤2*(r:ℝ):=by unfold r;linarith [hr.1]
  have hInv:(r:ℝ)⁻¹≤2*s⁻¹:=by
    rw [←div_eq_mul_inv,le_div_iff₀ hs]
    calc
      _≤(r:ℝ)⁻¹*(2*(r:ℝ)):=mul_le_mul_of_nonneg_left hhalf (inv_nonneg.mpr hrR.le)
      _=2:=by rw [←mul_assoc,mul_comm (r:ℝ)⁻¹ 2,mul_assoc,inv_mul_cancel₀ hrR.ne',mul_one]
  have hOp:=originalU06HeatOp_norm851 S (sub_nonneg.mpr hrs)
  let A:=originalU06HeatOp851 S (s-r)
  rw [originalU06RationalHeat_read851 S B hComp hs r hr0 hrs]
  change ‖A*B r*A‖≤_
  calc
    _≤‖A*B r‖*‖A‖:=norm_mul_le _ _
    _≤‖A*B r‖*1:=mul_le_mul_of_nonneg_left hOp (norm_nonneg _)
    _=‖A*B r‖:=mul_one _
    _≤‖A‖*‖B r‖:=norm_mul_le _ _
    _≤1*‖B r‖:=mul_le_mul_of_nonneg_right hOp (norm_nonneg _)
    _=‖B r‖:=one_mul _
    _≤C*((r:ℝ)⁻¹)^d:=hBound r hr0 hrl
    _≤C*(2*s⁻¹)^d:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hrR.le) hInv d) hC
    _=_:=by rw [mul_pow,mul_assoc]

def originalU06RationalHeatFamily851 : OriginalU06HeatFamily851 S where
  matrix:=originalU06RationalHeat851 S B
  degree:=d
  C:=C*2^d
  nonneg:=mul_nonneg hC (by positivity)
  heatBound:=fun s hs hle=>originalU06RationalHeat_bound851 S B hComp d C hC hBound hs hle
  compatibility:=fun s t hs ht=>originalU06RationalHeat_compat851 S B hComp hs ht

#print axioms originalU06RationalHeat_bound851
#print axioms originalU06RationalHeatFamily851
#print axioms originalU06HeatOp_add851
#print axioms originalU06RationalHeat_compare851
#print axioms originalU06RationalHeat_compat851
end
end XuGap.NativeSchwartz
