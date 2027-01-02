import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring
/-! Exact scalar stage determining radius, replayed through actual physical definitions. -/
namespace Step17Source.Occupied.Marked
noncomputable section
set_option maxHeartbeats 1000000

def actualOldNativeRatioStageBNum432(L cut P:ℕ):ℝ:=max (((cut+4:ℕ):ℝ)/(L:ℝ)+3) (((5*L+12*P:ℕ):ℝ)/(L:ℝ)+2)
def actualOldNativeRatioStageLNum432(L cut P:ℕ)(B:ℝ):ℝ:=max B (max ((cut+5:ℝ)/L+1) ((2*((L+8*P)/L)+3:ℕ)+2))
def actualOldNativeRatioStageFNum432(L cut P:ℕ)(Ds:ℝ):ℝ:=max (max ((cut+2:ℝ)/L+1) ((2*((L+8*P)/L)+3:ℕ)+1)) (((cut/L:ℕ):ℝ)+1+max ((cut/L:ℕ):ℝ) Ds+2)
def actualOldNativeRatioStageRowNum432(L cut P:ℕ)(Ds B:ℝ):ℝ:=max B (max (actualOldNativeRatioStageLNum432 L cut P B) (actualOldNativeRatioStageFNum432 L cut P Ds))
def actualOldNativeRatioStageRNum432(L cut P:ℕ)(r Ds:ℝ):ℝ:=
  let B:=actualOldNativeRatioStageBNum432 L cut P
  3*B+2*(r/10+2)+actualOldNativeRatioStageRowNum432 L cut P Ds B
def actualOldNativeRatioStageBallNum432(L cut P:ℕ)(r Ds:ℝ):ℕ:=⌈actualOldNativeRatioStageRNum432 L cut P r Ds⌉₊

theorem actualOldNativeRatioCoverStageNumeric432(L J0 cut:ℕ)(hL0:0<L)(r Ds Cds:ℝ)
    (hr:0≤r)(hDs:0≤Ds)(hC:0≤Cds)(hd:Ds≤Cds*(1+r))(hcut:(cut:ℝ)≤(L:ℝ)*r):
    let P:=(J0+3)*L
    let b:=actualOldNativeRatioStageBallNum432 L cut P r Ds
    let C:=100+100*((J0+3:ℕ):ℝ)+10*Cds
    actualOldNativeRatioStageRNum432 L cut P r Ds≤(b:ℝ)∧
      (b:ℝ)≤C*(1+r):=by
  intro P b C
  let J:ℝ:=((J0+3:ℕ):ℝ)
  let B:=actualOldNativeRatioStageBNum432 L cut P
  let R:=actualOldNativeRatioStageRNum432 L cut P r Ds
  have hL:0<(L:ℝ):=by exact_mod_cast hL0
  have hL1:1≤(L:ℝ):=by exact_mod_cast hL0
  have hJ:0≤J:=by dsimp [J];positivity
  have hJ0:J=(J0:ℝ)+3:=by dsimp [J];push_cast;ring
  have hP:(P:ℝ)=J*(L:ℝ):=by dsimp [P,J];push_cast;ring
  have hK:(L+8*P)/L=1+8*(J0+3):=by
    have he:L+8*P=L*(1+8*(J0+3)):=by dsimp [P];ring
    rw [he,Nat.mul_div_cancel_left _ hL0]
  have hcdiv:(cut:ℝ)/(L:ℝ)≤r:=(div_le_iff₀ hL).2 (by simpa [mul_comm] using hcut)
  have hd4:((cut+4:ℕ):ℝ)/(L:ℝ)≤r+4:=by
    push_cast
    rw [add_div]
    have hh:4/(L:ℝ)≤4:=(div_le_iff₀ hL).2 (by linarith)
    linarith
  have hB0:0≤B:=by
    unfold B actualOldNativeRatioStageBNum432
    exact (show (0:ℝ)≤((cut+4:ℕ):ℝ)/(L:ℝ)+3 by positivity).trans (le_max_left _ _)
  have hB:B≤r+7+12*J:=by
    unfold B actualOldNativeRatioStageBNum432
    refine max_le (by linarith) ?_
    push_cast
    rw [hP]
    have hh:(5*(L:ℝ)+12*(J*(L:ℝ)))/(L:ℝ)=5+12*J:=by field_simp [hL.ne'] <;> ring
    rw [hh]
    linarith
  have hRfloor:((cut/L:ℕ):ℝ)≤r:=by
    refine ((le_div_iff₀ hL).2 ?_ : ((cut/L:ℕ):ℝ)≤(cut:ℝ)/L).trans hcdiv
    exact_mod_cast Nat.div_mul_le_self cut L
  have h5:(cut+5:ℝ)/L≤r+5:=by
    rw [add_div]
    have hh:5/(L:ℝ)≤5:=(div_le_iff₀ hL).2 (by linarith)
    linarith
  have hLrad:actualOldNativeRatioStageLNum432 L cut P B≤r+20+16*J:=by
    unfold actualOldNativeRatioStageLNum432
    rw [hK]
    push_cast
    rw [←hJ0]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hFrad:actualOldNativeRatioStageFNum432 L cut P Ds≤2*r+20+16*J+Ds:=by
    unfold actualOldNativeRatioStageFNum432
    rw [hK]
    push_cast
    have h2:(cut+2:ℝ)/L≤r+5:=by
      exact (div_le_div_of_nonneg_right (by linarith) hL.le).trans h5
    have hm:max ((cut/L:ℕ):ℝ) Ds≤r+Ds:=max_le (by linarith) (by linarith)
    exact max_le (max_le (by linarith) (by rw [←hJ0];linarith)) (by linarith)
  have hrow:actualOldNativeRatioStageRowNum432 L cut P Ds B≤2*r+20+16*J+Ds:=by
    unfold actualOldNativeRatioStageRowNum432
    exact max_le (by linarith) (max_le (by linarith) hFrad)
  have hR:R≤6*r+45+52*J+Ds:=by
    unfold R actualOldNativeRatioStageRNum432
    change 3*B+2*(r/10+2)+actualOldNativeRatioStageRowNum432 L cut P Ds B≤_
    linarith
  have hRnon:0≤R:=by
    unfold R actualOldNativeRatioStageRNum432
    change 0≤3*B+2*(r/10+2)+actualOldNativeRatioStageRowNum432 L cut P Ds B
    have hh:0≤actualOldNativeRatioStageRowNum432 L cut P Ds B:=hB0.trans (le_max_left _ _)
    positivity
  have hb0:(R:ℝ)≤(b:ℝ):=Nat.le_ceil _
  have hb1:(b:ℝ)<R+1:=Nat.ceil_lt_add_one hRnon
  have hCb:6*r+46+52*J+Ds≤C*(1+r):=by
    dsimp [C]
    change _≤(100+100*J+10*Cds)*(1+r)
    nlinarith only [hd,hr,hJ,hC,mul_nonneg hJ hr,mul_nonneg hC hr]
  exact ⟨hb0,(hb1.le.trans (by linarith)).trans hCb⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioCoverStageNumeric432
