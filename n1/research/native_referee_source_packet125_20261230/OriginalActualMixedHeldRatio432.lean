import OriginalActualHeldMixedBellBudget432
import OriginalActualRatioEndpointEnvelope851
import Mathlib.Tactic
/-! Actual differentiated ratio Mayer factor of the original selected
linear/quadratic endpoint exponent. Every positive ordered derivative
keeps sqrt(b), NOT an unweighted score, and shares the same endpoints. -/
noncomputable section
namespace XuGap.OriginalActualMixedHeldRatio432
open OriginalActualHeldMixedBell432 OriginalActualHeldMixedBellBudget432
 ActualRatioEndpointEnvelope851
variable {M:Type*}

def ratioJet (f:List M→ℂ)(l:List M):ℂ:=
  if l=[] then Complex.exp (f [])-1
  else Complex.exp (f [])*blockSum f (partitions l)

theorem ratioJet_curve (F:List M→ℝ→ℂ)(a:M)(s:ℝ)(l:List M)
    (hF:∀p,HasDerivAt (F p) (F (a::p) s) s):
    HasDerivAt (fun t=>ratioJet (fun p=>F p t) l)
      (ratioJet (fun p=>F p s) (a::l)) s:=by
  cases l with
  | nil=>
    simpa [ratioJet,partitions,strikeMark,blockSum,blockTerm] using (hF []).cexp.sub_const (1:ℂ)
  | cons b p=>
    simpa [ratioJet] using actual_mixed_score_step 1 F s a (b::p) (hF []) (fun _ _ u _=>hF u)

theorem actual_ratioJet_nonempty_price (f:List M→ℂ)(l:List M)(hl:l≠[])
    (x P B:ℝ)(hx:0≤x)(hx1:x≤1)(hP:0≤P)(hB:1≤B)
    (h₀:‖f []‖≤x^2*P)
    (h:∀L∈partitions l,∀p∈L,‖f p‖≤B*(x^2*P)):
    ‖ratioJet f l‖≤((partitions l).length:ℝ)*B^l.length*(l.length.factorial:ℝ)*x*Real.exp (2*x*P):=by
  have hB0:0≤B:=by linarith
  let v:=x*P
  have hv:0≤v:=mul_nonneg hx hP
  have hxy:x^2*P≤v:=by dsimp [v];nlinarith [mul_le_mul_of_nonneg_right hx1 (mul_nonneg hx hP)]
  have he:‖Complex.exp (f [])‖≤Real.exp v:=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (h₀.trans hxy))
  let A:=B^l.length*(l.length.factorial:ℝ)*x*Real.exp v
  have hA:0≤A:=by dsimp [A];positivity
  have hbell:‖blockSum f (partitions l)‖≤((partitions l).length:ℝ)*A:=by
    apply blockSum_norm
    intro L hL
    obtain ⟨hp,hn⟩:=partition_preserves l L hL
    have hk:L.length≤l.length:=(blocks_le_marks L hn).trans_eq hp.length_eq
    have hr:L.length≠0:=by
      intro hzero
      have hL0:=List.length_eq_zero_iff.mp hzero
      apply hl
      have ht:l.length=0:=by rw [←hp.length_eq,hL0];simp
      exact List.length_eq_zero_iff.mp ht
    have hxp:x^L.length≤x:=by
      obtain ⟨n,hn'⟩:=Nat.exists_eq_succ_of_ne_zero hr
      rw [hn',pow_succ]
      exact mul_le_of_le_one_left hx (pow_le_one₀ hx hx1)
    have hbp:B^L.length≤B^l.length:=pow_le_pow_right₀ hB hk
    have hpv:v^L.length≤(L.length.factorial:ℝ)*Real.exp v:=by
      have hf:0<(L.length.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
      have hq:=(div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp v hv L.length)
      simpa [mul_comm] using hq
    have hfp:(L.length.factorial:ℝ)≤l.length.factorial:=by exact_mod_cast Nat.factorial_le hk
    calc
      _≤(B*(x^2*P))^L.length:=blockTerm_norm f L _ (by positivity) (h L hL)
      _=B^L.length*x^L.length*v^L.length:=by
        rw [show B*(x^2*P)=B*x*v by dsimp [v];ring,mul_pow,mul_pow]
      _≤B^l.length*x*((l.length.factorial:ℝ)*Real.exp v):=by
        exact mul_le_mul (mul_le_mul hbp hxp (pow_nonneg hx _) (pow_nonneg hB0 _))
          (hpv.trans (mul_le_mul_of_nonneg_right hfp (Real.exp_nonneg _))) (pow_nonneg hv _) (by positivity)
      _=A:=by dsimp [A];ring
  rw [ratioJet,if_neg hl,norm_mul]
  calc
    _≤Real.exp v*(((partitions l).length:ℝ)*A):=mul_le_mul he hbell (norm_nonneg _) (Real.exp_nonneg _)
    _=_:=by dsimp [A,v];rw [show Real.exp (2*x*P)=Real.exp (x*P)*Real.exp (x*P) by rw [←Real.exp_add];congr 1;ring];ring

theorem actual_ratioJet_empty_price (f:List M→ℂ)(x P:ℝ)(hx:0≤x)(hx1:x≤1)(hP:0≤P)
    (h:‖f []‖≤x^2*P):
    ‖ratioJet f []‖≤x*Real.exp (2*x*P):=by
  simpa [ratioJet] using actualRatioOne x P (f []) hx hx1 hP h

end XuGap.OriginalActualMixedHeldRatio432
#print axioms XuGap.OriginalActualMixedHeldRatio432.ratioJet_curve
#print axioms XuGap.OriginalActualMixedHeldRatio432.actual_ratioJet_nonempty_price
#print axioms XuGap.OriginalActualMixedHeldRatio432.actual_ratioJet_empty_price
