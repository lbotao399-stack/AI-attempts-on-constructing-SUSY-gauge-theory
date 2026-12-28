import XuGap.ActualEvenPointShell
import XuGap.ActualOddBoostPowers57
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (K:ActualOperators8Labels X.fields) (i:ι) (hi:X.fields.parity i=false)
 (j:ℝ)
 (hQBoost:∀ τ:ℝ,0<τ→τ≤1→∃ a:L,
      X.action.momentum a=rapidityMap actualLongitudinalAxis τ∧
      ∀ x u v,(X.fields.form (K.qLabel 0 i)).read x u v=(↑(τ^(j+1/2)):ℂ)*
        (X.fields.form (K.qLabel 0 i)).read (X.action.position a x)
        (X.action.transform a u) (X.action.transform a v))
 (hBBoost:∀ τ:ℝ,0<τ→τ≤1→∃ a:L,
      X.action.momentum a=rapidityMap actualLongitudinalAxis τ∧
      ∀ x u v,(X.fields.form (K.barLabel 0 i)).read x u v=(↑(τ^(j+1/2)):ℂ)*
        (X.fields.form (K.barLabel 0 i)).read (X.action.position a x)
        (X.action.transform a u) (X.action.transform a v))
theorem actualRefined_even_power {E s L₀:ℝ} (hE:0<E) (hs:0<s) (_hL:0<L₀) (j:ℝ):
    √(E*L₀)*(E*s)^(j+1/2+1)/(E*s)=E^(j+1)*√L₀*s^(j+1/2):=by
  rw [Real.rpow_add (mul_pos hE hs),Real.rpow_one,←mul_assoc,
    mul_div_cancel_right₀ _ (mul_pos hE hs).ne',Real.sqrt_mul hE.le,
    Real.mul_rpow hE.le hs.le,Real.sqrt_eq_rpow E]
  calc
    _ = (E^(j+1/2)*E^((1:ℝ)/2))*√L₀*s^(j+1/2):=by ring
    _ = _:=by rw [←Real.rpow_add hE,show j+1/2+1/2=j+1 by ring]
include hi hQBoost hBBoost in
theorem actualEvenBoost_refined6 {R:ℝ} (hR:0<R) (χ:CompactTransfer)
    (hn:∀ k∈tsupport χ.f,⟪k,nullChart 0⟫_ℝ≠0) (hsupp:∀ k,χ.test k≠0→‖k‖≤R):
    ∃ C₀:ℝ,0≤C₀∧∀ s L₀:ℝ,0<s→0<L₀→∀ ε:ℝ,0<ε→
      ∀ᶠ E:ℝ in 𝓝[>] 0,
        ‖shellRead χ.test (E*s) (S.moving (physicalPoint (X.fields.form i) (E*L₀) 0) (E*L₀) 1)‖≤
          (C₀+ε)*E^(j+1)*√L₀*s^(j+1/2):=by
  obtain ⟨d,hd,hs'⟩:=patch_divide χ (nullChart 0) hn
  have hqd:X.fields.parity (K.qLabel 0 i)=true:=by rw [K.qParity,hi];rfl
  have hbd:X.fields.parity (K.barLabel 0 i)=true:=by rw [K.barParity,hi];rfl
  obtain ⟨C,hC,hq⟩:=actualOddBoost_refined5 X K _ hqd (j+1/2) hQBoost hR d (fun k hk=>hsupp _ (hs' k hk))
  obtain ⟨D,hD,hb⟩:=actualOddBoost_refined5 X K _ hbd (j+1/2) hBBoost hR d (fun k hk=>hsupp _ (hs' k hk))
  refine ⟨2*(C+D),by positivity,fun s L₀ hs hL ε hε=>?_⟩
  filter_upwards [self_mem_nhdsWithin,hq s L₀ hs hL (ε/4) (by positivity),hb s L₀ hs hL (ε/4) (by positivity)] with E hE hq' hb'
  have he:0<E:=hE
  have h:=actualEvenPoint_shell X K i hi (E:=E*L₀) (mul_pos he hL) (θ:=E*s) (mul_pos he hs)
    χ.test d hd _ _ hq' hb'
  refine h.trans_eq ?_
  rw [show ((C+ε/4)*(E*s)^(j+1/2+1)+(D+ε/4)*(E*s)^(j+1/2+1))=
      (C+D+ε/2)*(E*s)^(j+1/2+1) by ring]
  calc
    _ = 2*(C+D+ε/2)*(√(E*L₀)*(E*s)^(j+1/2+1)/(E*s)):=by ring
    _ = _:=by rw [actualRefined_even_power he hs hL];ring
include hi hQBoost hBBoost in
theorem actualEvenBoost_coarse7 {R D₀:ℝ} (hR:0<R) (hD₀:0<D₀) (χ:CompactTransfer)
    (hn:∀ k∈tsupport χ.f,⟪k,nullChart 0⟫_ℝ≠0) (hsupp:∀ k,χ.test k≠0→‖k‖≤R):
    ∃ C₀:ℝ,0≤C₀∧∀ E s L₀:ℝ,0<E→0<s→0<L₀→E*L₀≤1→s≤D₀*L₀→
      ‖shellRead χ.test (E*s) (S.moving (physicalPoint (X.fields.form i) (E*L₀) 0) (E*L₀) 1)‖≤
        C₀*(E*L₀)^(j+1)*√(s/L₀):=by
  obtain ⟨d,hd,hs'⟩:=patch_divide χ (nullChart 0) hn
  have hqd:X.fields.parity (K.qLabel 0 i)=true:=by rw [K.qParity,hi];rfl
  have hbd:X.fields.parity (K.barLabel 0 i)=true:=by rw [K.barParity,hi];rfl
  obtain ⟨C,hC,hq⟩:=actualOddBoost_coarse7 X K _ hqd (j+1/2) hQBoost hR hD₀ d (fun k hk=>hsupp _ (hs' k hk))
  obtain ⟨D,hD,hb⟩:=actualOddBoost_coarse7 X K _ hbd (j+1/2) hBBoost hR hD₀ d (fun k hk=>hsupp _ (hs' k hk))
  refine ⟨2*(C+D),by positivity,fun E s L₀ hE hs hL hsmall hsl=>?_⟩
  have h:=actualEvenPoint_shell X K i hi (E:=E*L₀) (mul_pos hE hL) (θ:=E*s) (mul_pos hE hs)
    χ.test d hd _ _ (hq E s L₀ hE hs hL hsmall hsl) (hb E s L₀ hE hs hL hsmall hsl)
  have hratio:(E*s)/(E*L₀)=s/L₀:=by field_simp;ring
  refine h.trans_eq ?_
  rw [show (C * (E*L₀)^(j+1/2+1)*(s/L₀)^((3:ℝ)/2)+D*(E*L₀)^(j+1/2+1)*(s/L₀)^((3:ℝ)/2))=
    (C+D)*(E*L₀)^(j+1/2+1)*(s/L₀)^((3:ℝ)/2) by ring,←hratio]
  rw [show 2*√(E*L₀)*((C+D)*(E*L₀)^(j+1/2+1)*((E*s)/(E*L₀))^((3:ℝ)/2))=
     2*(√(E*L₀)*((C+D)*(E*L₀)^(j+1/2+1)*((E*s)/(E*L₀))^((3:ℝ)/2))) by ring,
     even_power (mul_pos hE hL) (mul_pos hE hs) (C+D) j,
     hratio]
  field_simp
  ring
#print axioms XuGap.actualRefined_even_power
#print axioms XuGap.actualEvenBoost_refined6
#print axioms XuGap.actualEvenBoost_coarse7
end XuGap
