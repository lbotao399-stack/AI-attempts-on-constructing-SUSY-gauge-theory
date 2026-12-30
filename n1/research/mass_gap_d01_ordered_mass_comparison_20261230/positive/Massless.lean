import PositiveMass.AllLabels
import PositiveMass.Couplings

/-! The massless target is equivalent to a positive trajectory tied to its own zero-mass limit. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {cap : ℕ → ℝ}
open MeasureTheory

theorem identical (he : tr' = tr) (hr : S.ren = R.ren) (h : IsLatticeLimit R v) :
    IsLatticeLimit S v := by
  cases he
  have ee : S = R := by cases S; cases R; cases hr; rfl
  exact ee.symm ▸ h

theorem erase_zero (h : tr.Massless) : massless tr = tr := by
  have he : tr.m = fun _ _ => 0 := funext fun i => funext fun N => h i N
  cases tr
  simp only at he
  cases he
  rfl

theorem EveryLabel.same (h : EveryLabel D X) :
    SameCorr (carry D) D.R :=
  h.2.2.2.2.2.2.2.2.1.corr

def CommonFinal (cap : ℕ → ℝ) : Prop :=
  ∃ (s : Trajectory) (D X : Notes s) (v : Vacua), common s cap ∧ EveryLabel D X ∧
    IsLatticeLimit (carry D) v ∧ ∀ᵐ l ∂v.μ, LatticeGap.Good (v.T l)

theorem common_final (hc : ∀ N, 0 < cap N) :
    LatticeGap.FinalMassless ↔ CommonFinal cap := by
  constructor
  · rintro ⟨tr,R,v,h₀,hv,hg⟩
    obtain ⟨s,D,X,he,hm,hr,_,hu⟩ := both tr (atZero R) (atZero R) hc
    have hi : IsLatticeLimit D.R v :=
      identical (he.trans (erase_zero h₀)) hr hv
    exact ⟨s,D,X,v,hm,hu,hu.same.lattice hi,hg⟩
  · rintro ⟨s,D,X,v,_,hu,hv,hg⟩
    exact ⟨massless s,D.R,v,fun _ _ => rfl,hu.same.swap.lattice hv,hg⟩

#print axioms PositiveMass.identical
#print axioms PositiveMass.erase_zero
#print axioms PositiveMass.EveryLabel.same
#print axioms PositiveMass.CommonFinal
#print axioms PositiveMass.common_final

end PositiveMass
end
