import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! Explicit stage-local dimensions for the original actual selected noise
and active lower chart, in the same coarse parent metric. Every bound
here is independent of the physical period, and the physical period
is only required to exceed the explicitly named finite geometry. -/
namespace Step17Source.Occupied.Marked
noncomputable section

def actualOldNativeCanonicalSectorStageK432(L P:ℕ):ℕ:=4*L+8*P
def actualOldNativeCanonicalSectorStageD432(L P:ℕ):ℕ:=5*L+12*P+2
def actualOldNativeCanonicalSectorStageR432(L P:ℕ):ℕ:=
  max (actualOldNativeCanonicalSectorStageD432 L P+3+
      (2*L+2*actualOldNativeCanonicalSectorStageK432 L P+4)/L)
    (actualOldNativeCanonicalSectorStageD432 L P+6)
def actualOldNativeCanonicalSectorFloorR432(L P:ℕ):ℕ:=60*(5*L+12*P)+20

theorem actualOldNativeCanonicalSectorStageGeometry432(L P:ℕ)(hL:0<L) :
    let K:=actualOldNativeCanonicalSectorStageK432 L P
    let D:=actualOldNativeCanonicalSectorStageD432 L P
    let R:=actualOldNativeCanonicalSectorStageR432 L P
    let Rf:=actualOldNativeCanonicalSectorFloorR432 L P
    4*L≤K∧
      ((5*L+12*P:ℕ):ℝ)/(L:ℝ)+2≤(D:ℝ)∧
      D+3+(2*L+2*K+4)/L≤R∧D+6≤R∧
      ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→
        (R:ℝ)≤10*r-((5*L+12*P:ℕ):ℝ)/(L:ℝ)-2∧
        ((Rf+3+(2*L+2*(L+8*P)+4)/L:ℕ):ℝ)≤10*r∧
        ((Rf+6:ℕ):ℝ)≤10*r:=by
  intro K D R Rf
  have hLp:0<(L:ℝ):=by exact_mod_cast hL
  have hL1:(1:ℝ)≤(L:ℝ):=by exact_mod_cast hL
  have hB:0≤((5*L+12*P:ℕ):ℝ):=by positivity
  have hd:((5*L+12*P:ℕ):ℝ)/(L:ℝ)+2≤(D:ℝ):=by
    have hb:((5*L+12*P:ℕ):ℝ)/(L:ℝ)≤((5*L+12*P:ℕ):ℝ):=
      (div_le_iff₀ hLp).2 (by nlinarith only [mul_nonneg hB (sub_nonneg.mpr hL1)])
    dsimp [D,actualOldNativeCanonicalSectorStageD432]
    push_cast
    push_cast at hb
    linarith
  refine ⟨by unfold K actualOldNativeCanonicalSectorStageK432;omega,hd,?_,?_,?_⟩
  · exact le_max_left _ _
  · exact le_max_right _ _
  let r0:ℝ:=200+(R:ℝ)+(D:ℝ)+((Rf+3+(2*L+2*(L+8*P)+4)/L:ℕ):ℝ)+((Rf+6:ℕ):ℝ)
  have hr0:200≤r0:=by unfold r0; linarith [show 0≤(R:ℝ) by positivity,show 0≤(D:ℝ) by positivity,show 0≤((Rf+3+(2*L+2*(L+8*P)+4)/L:ℕ):ℝ) by positivity,show 0≤((Rf+6:ℕ):ℝ) by positivity]
  refine ⟨r0,hr0,?_⟩
  intro r hr
  have h1:(R:ℝ)+(D:ℝ)≤r0:=by unfold r0; linarith [show 0≤((Rf+3+(2*L+2*(L+8*P)+4)/L:ℕ):ℝ) by positivity,show 0≤((Rf+6:ℕ):ℝ) by positivity]
  have h2:((Rf+3+(2*L+2*(L+8*P)+4)/L:ℕ):ℝ)≤r0:=by unfold r0; linarith [show 0≤(R:ℝ) by positivity,show 0≤(D:ℝ) by positivity,show 0≤((Rf+6:ℕ):ℝ) by positivity]
  have h3:((Rf+6:ℕ):ℝ)≤r0:=by unfold r0; linarith [show 0≤(R:ℝ) by positivity,show 0≤(D:ℝ) by positivity,show 0≤((Rf+3+(2*L+2*(L+8*P)+4)/L:ℕ):ℝ) by positivity]
  refine ⟨by linarith,by linarith,by linarith⟩

theorem actualOldNativeCanonicalSectorPeriodGeometry432(L P:ℕ)(hL:0<L):
    let K:=actualOldNativeCanonicalSectorStageK432 L P
    let D:=actualOldNativeCanonicalSectorStageD432 L P
    let Rf:=actualOldNativeCanonicalSectorFloorR432 L P
    ∃M0:ℕ,0<M0∧∀M:ℕ,M0≤M→
      2*(5*L+12*P)+1<L*M∧2*Rf+2<M∧
      2*(2*L+2*(L+8*P)+2)+2<L*M∧
      2*(2*L+2*K+2)+2<L*M∧2*D+2<M:=by
  intro K D Rf
  let M0:=1+2*(5*L+12*P)+1+(2*Rf+2)+(2*(2*L+2*(L+8*P)+2)+2)+(2*(2*L+2*K+2)+2)+(2*D+2)
  refine ⟨M0,by unfold M0;omega,?_⟩
  intro M hM
  have hML:M≤L*M:=by
    have hL1:1≤L:=by omega
    simpa using Nat.mul_le_mul_right M hL1
  unfold M0 at hM
  omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSectorStageGeometry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSectorPeriodGeometry432
