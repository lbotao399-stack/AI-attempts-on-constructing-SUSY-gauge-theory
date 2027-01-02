import OriginalActualWickPhysicalKey851
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualWickGeneratedBase851 ActualWickPhysicalKey851
open scoped BigOperators
noncomputable section
variable {Z Out SK:Type}[LinearOrder Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
structure ActualWickValues where
  key:Fin n↪SK
  openCoeff:Z→∀i,O i→ℂ
  pairCoeff:Z→∀i j,PT i j→ℂ
  target:∀i,O i→Out
  out:Finset Out
  h:ℝ
  scalar:Z→ℂ

variable (W0:ActualWickValues (Z:=Z) (Out:=Out) (O:=O) (PT:=PT))
def actualClippedWickValue (rare:Z→Prop)(z:Z):ℂ:=by
  classical
  exact if rare z then W0.scalar z*originalActualBaseRead (W0.openCoeff z)
    (fun i j=>W0.pairCoeff z i (W0.key j)) W0.target W0.h W0.out else 0

theorem actualClippedWickBound (rare:Z→Prop)(z:Z)(wo:∀i,O i→ℝ)(wp:∀i j,PT i j→ℝ)
    (s b scalarCap:ℝ)(hh:0<W0.h)(hb:0<b)(hs:0≤scalarCap)(hS:0≤s)
    (ho:∀i p,‖W0.openCoeff z i p‖≤wo i p)(hp:∀i j p,‖W0.pairCoeff z i j p‖≤wp i j p)
    (hopen:∀i,∑p,wo i p≤s)(hpair:∀i,∑j,∑p,wp i j p≤b)
    (hscalar:‖W0.scalar z‖≤scalarCap):
    ‖actualClippedWickValue W0 rare z‖≤scalarCap*(s+2*(Real.sqrt b/W0.h))^n:=by
  classical
  unfold actualClippedWickValue
  by_cases he:rare z
  · rw [if_pos he,norm_mul]
    exact mul_le_mul hscalar (actualFullPhysicalKeyBaseBound W0.key (W0.openCoeff z) (W0.pairCoeff z)
      W0.target wo wp W0.h b s W0.out hh hb ho hp hopen hpair) (norm_nonneg _) hs
  · rw [if_neg he,norm_zero]
    positivity

end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualClippedWickValue
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualClippedWickBound
