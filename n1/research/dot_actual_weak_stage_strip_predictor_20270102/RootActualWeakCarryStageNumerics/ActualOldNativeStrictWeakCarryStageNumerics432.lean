import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
/-! Original P=(J+3)L selected raw weak and carry geometry scalar
thresholds, all constants fixed before L and the physical period.
No claim of original stage scheduling or boundary exclusion. -/
namespace Step17Source.Occupied.Marked
theorem actualOldNativeStrictWeakCarryStageNumerics432
    (J:ℕ)(δF δQ εweak:ℝ)(hF:0<δF)(hQ:0<δQ)(hε:0<εweak):
    ∃r0 T0:ℝ,200≤r0∧0<T0∧∀ L M cut:ℕ,0<L→
      ∀r tc Rg:ℝ,r0≤r→0≤tc→tc≤T0→0≤Rg→Rg≤r→
      (cut:ℝ)≤(L:ℝ)*r→2*(2*(1+8*(J+3))+3)+2<M→
      let P:=(J+3)*L
      let K:=L+8*P
      let D:=2*(K/L)+3
      let E:=((K/L+4:ℕ):ℝ)*(6*tc*(2*(D:ℝ)+2))
      2*D+2<M∧
      ((cut/L+1:ℕ):ℝ)+Rg+2≤10*r-((cut+4:ℕ):ℝ)/(L:ℝ)-2∧
      ((cut/L:ℕ):ℝ)+Rg+2≤10*r-((5*L+12*P:ℕ):ℝ)/(L:ℝ)-2∧
      ((D+4:ℕ):ℝ)+1≤10*r-((5*L+12*P:ℕ):ℝ)/(L:ℝ)-2∧
      3*E<1∧3*E<δF∧3*E<εweak∧(25*E)^2/2<δQ:=by
  let k:ℕ:=1+8*(J+3)
  let d:ℕ:=2*k+3
  let C:ℝ:=((k+4:ℕ):ℝ)*6*(2*(d:ℝ)+2)
  let q:ℝ:=min 1 (min δF (min εweak (Real.sqrt (2*δQ)/25)))
  let r0:ℝ:=200+(d:ℝ)+7+12*((J+3:ℕ):ℝ)
  let T0:ℝ:=q/(2*(1+3*C))
  have hC:0≤C:=by dsimp [C];positivity
  have hq:0<q:=by
    unfold q
    exact lt_min (by norm_num) (lt_min hF (lt_min hε (by positivity)))
  have hT:0<T0:=div_pos hq (by positivity)
  have hd0:0≤(d:ℝ):=by positivity
  have hJ0:0≤((J+3:ℕ):ℝ):=by positivity
  have hr0:200≤r0:=by dsimp [r0];linarith
  refine ⟨r0,T0,hr0,hT,?_⟩
  intro L M cut hL r tc Rg hr htc ht hRg hRgr hcut hM P K D E
  have hrbase:200≤r:=hr0.trans hr
  have hK:K/L=k:=by
    change (L+8*((J+3)*L))/L=1+8*(J+3)
    rw [show L+8*((J+3)*L)=(1+8*(J+3))*L by ring,Nat.mul_div_cancel _ hL]
  have hD:D=d:=by change 2*(K/L)+3=2*k+3;rw [hK]
  have hLp:0<(L:ℝ):=by exact_mod_cast hL
  have hL1:1≤(L:ℝ):=by exact_mod_cast hL
  have hcut':(cut:ℝ)/(L:ℝ)≤r:=(div_le_iff₀ hLp).2 (by simpa [mul_comm] using hcut)
  have hcutNat:((cut/L:ℕ):ℝ)≤(cut:ℝ)/(L:ℝ):=by
    apply (le_div_iff₀ hLp).2
    exact_mod_cast Nat.div_mul_le_self cut L
  have h4:(4:ℝ)/(L:ℝ)≤4:=(div_le_iff₀ hLp).2 (by linarith)
  have hreach:((5*L+12*P:ℕ):ℝ)/(L:ℝ)=5+12*((J+3:ℕ):ℝ):=by
    dsimp [P]
    push_cast
    field_simp [hLp.ne']
    <;> ring
  have hE:E=C*tc:=by
    change ((K/L+4:ℕ):ℝ)*(6*tc*(2*(D:ℝ)+2))=_
    rw [hK,hD]
    unfold C
    ring
  have hE0:0≤E:=by rw [hE];positivity
  have hprice:3*E<q:=by
    have hle:3*C*tc≤3*C*T0:=mul_le_mul_of_nonneg_left ht (by positivity)
    have hs:3*C*T0<q:=by
      unfold T0
      rw [←mul_div_assoc]
      apply (div_lt_iff₀ (by positivity:0<2*(1+3*C))).2
      nlinarith [mul_nonneg hC hq.le]
    rw [hE,←mul_assoc]
    exact hle.trans_lt hs
  have hq1:q≤1:=min_le_left _ _
  have hqF:q≤δF:=(min_le_right _ _).trans (min_le_left _ _)
  have hqε:q≤εweak:=((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hqQ:q≤Real.sqrt (2*δQ)/25:=((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hQbound:25*E<Real.sqrt (2*δQ):=by
    have ht':3*E<Real.sqrt (2*δQ)/25:=hprice.trans_le hqQ
    linarith
  have hsqrt:0≤Real.sqrt (2*δQ):=Real.sqrt_nonneg _
  have hsquare:(25*E)^2<(Real.sqrt (2*δQ))^2:=(sq_lt_sq₀ (by positivity) hsqrt).2 hQbound
  rw [Real.sq_sqrt (by positivity:0≤2*δQ)] at hsquare
  refine ⟨by rw [hD];exact hM,?_,?_,?_,hprice.trans_le hq1,hprice.trans_le hqF,hprice.trans_le hqε,by linarith⟩
  · push_cast
    rw [add_div]
    linarith only [hrbase,hcut',hcutNat,h4,hRgr]
  · rw [hreach]
    dsimp [r0] at hr
    linarith
  · rw [hD,hreach]
    push_cast
    dsimp [r0] at hr
    push_cast at hr
    linarith only [hr,hrbase]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStrictWeakCarryStageNumerics432
