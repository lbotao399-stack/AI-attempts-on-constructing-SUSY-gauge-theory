import Recovered.Schur
import XuGap.ActualStationaryTwoPhaseReality948

/-! A sum over Taylor degrees. Each positive degree has one factor of the measured curvature size. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryTwoPhaseReality948
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
local notation "Jt" => Jet (R := Mat)
variable {X Y U V H D Q Z : Jet (R := Matrix I I ℂ)} {a b c d e q : ℝ}

def priced (q : ℝ) (X : Jet (R := Matrix I I ℂ)) (B : ℝ) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w ≤ B ∧
    edges X.c0 u ∧ edges X.c1 (v*q) ∧ edges X.c2 (w*q)

omit [DecidableEq I] in
theorem price_up (h : priced q X a) (hab : a ≤ b) : priced q X b := by
  rcases h with ⟨u,v,w,hu,hv,hw,t,g,k,l⟩
  exact ⟨u,v,w,hu,hv,hw,t.trans hab,g,k,l⟩

omit [DecidableEq I] in
theorem price_pos (h : priced q X a) : 0 ≤ a := by
  rcases h with ⟨u,v,w,hu,hv,hw,t,_⟩
  exact le_trans (by positivity) t

theorem price_zero (q : ℝ) : priced q (zeroJet (R := Mat)) 0 := by
  refine ⟨0,0,0,le_rfl,le_rfl,le_rfl,by norm_num,?_⟩
  simp only [zero_mul]
  exact ⟨edges_zero,edges_zero,edges_zero⟩

theorem price_one (q : ℝ) : priced q (one (R := Mat)) 1 := by
  refine ⟨1,0,0,zero_le_one,le_rfl,le_rfl,by norm_num,?_⟩
  simp only [zero_mul]
  exact ⟨edges_one,edges_zero,edges_zero⟩

theorem price_neg (h : priced q X a) : priced q (neg X) a := by
  rcases h with ⟨u,v,w,hu,hv,hw,t,g,k,l⟩
  exact ⟨u,v,w,hu,hv,hw,t,edges_neg g,edges_neg k,edges_neg l⟩

theorem price_sub (h : priced q X a) (k : priced q Y b) :
    priced q (sub X Y) (a+b) := by
  rcases h with ⟨u,v,w,hu,hv,hw,t,x,y,z⟩
  rcases k with ⟨r,s,l,hr,hs,hl,m,e,f,g⟩
  refine ⟨u+r,v+s,w+l,by positivity,by positivity,by positivity,
    by linarith only [t,m],edges_sub x e,?_,?_⟩
  · rw [add_mul]
    exact edges_sub y f
  rw [add_mul]
  exact edges_sub z g

omit [DecidableEq I] in
theorem price_components (hq : 0 ≤ q) (h : priced q X a) :
    edges X.c0 a ∧ edges X.c1 (a*q) ∧ edges X.c2 (a*q) := by
  rcases h with ⟨u,v,w,hu,hv,hw,t,x,y,z⟩
  exact ⟨widen x (by linarith),
    widen y (mul_le_mul_of_nonneg_right (by linarith) hq),
    widen z (mul_le_mul_of_nonneg_right (by linarith) hq)⟩

#print axioms XuGap.MagneticGrid.Recovered.priced
#print axioms XuGap.MagneticGrid.Recovered.price_up
#print axioms XuGap.MagneticGrid.Recovered.price_pos
#print axioms XuGap.MagneticGrid.Recovered.price_zero
#print axioms XuGap.MagneticGrid.Recovered.price_one
#print axioms XuGap.MagneticGrid.Recovered.price_neg
#print axioms XuGap.MagneticGrid.Recovered.price_sub
#print axioms XuGap.MagneticGrid.Recovered.price_components

end XuGap.MagneticGrid.Recovered
end
