import ActualOldNativeSharpNoiseBeforeL432
namespace Step17Source.Occupied.Marked
/-- The selected original no-Bad margins for P=(J+3)L, with an
actual fine cutoff no larger than Lr, have a uniform stage choice
before L and periods. The chord threshold uses the true sharp crossing
coefficient and the genuine coarse-face tc. -/
theorem actualOldNativeSharpNoiseStageNumerics432 (J : ℕ) (δF : ℝ) (hδF : 0<δF) :
    ∃ r0 T0 : ℝ, 200≤r0 ∧ 0<T0 ∧ ∀ L M cut : ℕ, 0<L →
      ∀ r tc : ℝ, r0≤r → 0≤tc → tc≤T0 → (cut:ℝ)≤(L:ℝ)*r →
      2*(2*(1+8*(J+3))+3)+2<M →
      let P:=(J+3)*L
      let K:=L+8*P
      let D:=2*(K/L)+3
      2*D+2<M ∧
      (cut:ℝ)/(L:ℝ)+3≤10*r-((cut+4:ℕ):ℝ)/(L:ℝ)-2 ∧
      ((D+2:ℕ):ℝ)+1≤10*r-((5*L+12*P:ℕ):ℝ)/(L:ℝ)-2 ∧
      3*((K/L+4:ℕ):ℝ)*(6*tc*(2*(D:ℝ)+2))<1 ∧
      3*((K/L+4:ℕ):ℝ)*(6*tc*(2*(D:ℝ)+2))<δF := by
  let k:ℕ:=1+8*(J+3)
  let d:ℕ:=2*k+3
  let C:ℝ:=3*((k+4:ℕ):ℝ)*6*(2*(d:ℝ)+2)
  let r0:ℝ:=200+(d:ℝ)+5+12*((J+3:ℕ):ℝ)
  let T0:ℝ:=min 1 δF/(2*(1+C))
  have hC:0≤C:=by dsimp [C];positivity
  have hT:0<T0:=div_pos (lt_min (by norm_num) hδF) (by positivity)
  have hD0:0≤(d:ℝ):=by positivity
  have hJ0:0≤((J+3:ℕ):ℝ):=by positivity
  have hr0:200≤r0:=by dsimp [r0];linarith
  refine ⟨r0,T0,hr0,hT,?_⟩
  intro L M cut hL r tc hr htc ht hcut hM P K D
  have hrbase:200≤r:=hr0.trans hr
  have hK:K/L=k:=(actualOldNativeSharpNoiseBeforeL432 J L hL).1
  have hD:D=d:=by change 2*(K/L)+3=2*k+3;rw [hK]
  have hLp:0<(L:ℝ):=by exact_mod_cast hL
  have hL1:1≤(L:ℝ):=by exact_mod_cast hL
  have hcut':(cut:ℝ)/(L:ℝ)≤r:=(div_le_iff₀ hLp).2 (by simpa [mul_comm] using hcut)
  have h4:(4:ℝ)/(L:ℝ)≤4:=(div_le_iff₀ hLp).mpr (by linarith)
  have hreach:((5*L+12*P:ℕ):ℝ)/(L:ℝ)=5+12*((J+3:ℕ):ℝ):=by
    dsimp [P]
    push_cast
    field_simp [hLp.ne']
    <;> ring
  have hsmall:C*tc<min 1 δF:=by
    have hle:=mul_le_mul_of_nonneg_left ht hC
    have hs:C*T0<min 1 δF:=by
      dsimp [T0]
      rw [←mul_div_assoc]
      apply (div_lt_iff₀ (by positivity:0<2*(1+C))).2
      nlinarith [mul_pos (lt_min (by norm_num : (0:ℝ)<1) hδF) (show 0<2+C by linarith)]
    exact hle.trans_lt hs
  have hcoef:3*((K/L+4:ℕ):ℝ)*(6*tc*(2*(D:ℝ)+2))=C*tc:=by rw [hK,hD];unfold C;ring
  refine ⟨by rw [hD];exact hM,?_,?_,?_,?_⟩
  · push_cast
    rw [add_div]
    dsimp [r0] at hr
    linarith
  · rw [hD,hreach]
    push_cast
    dsimp [r0] at hr
    push_cast at hr hJ0
    linarith only [hr,hJ0,hD0,hrbase]
  · exact hcoef.le.trans_lt (hsmall.trans_le (min_le_left _ _))
  · exact hcoef.le.trans_lt (hsmall.trans_le (min_le_right _ _))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharpNoiseStageNumerics432
