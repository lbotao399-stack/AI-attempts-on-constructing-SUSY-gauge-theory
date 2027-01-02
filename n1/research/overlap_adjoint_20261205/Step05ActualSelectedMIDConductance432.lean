import ActualComparisonHybridRegionComponents432
import Paper.Functional
import Mathlib.Tactic

/-! Literal actual selected MID numerical conductance. X is the
clipped raw MID field, Vs is the independently repaired HARD-fine
two-link product. No identification of X and Vs through clipping.
The per-link hybrid region uses actual fixed membership. Core-safe
source, no duplicate full path bank imports. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {N:ℕ+}{k:ℕ}

def actualAdjointConductance432 (g h:Paper.SU2):ℝ:=‖Paper.adjoint g-Paper.adjoint h‖

private theorem actualConductanceAdjointNormOne432 (g:Paper.SU2):‖Paper.adjoint g‖=1:=by
  have h:=Matrix.l2_opNorm_conjTranspose_mul_self (Paper.adjoint g)
  have hu:star (Paper.adjoint g)*Paper.adjoint g=1:=
    Matrix.mem_unitaryGroup_iff'.mp (Paper.adjoint_unitary g)
  rw [←Matrix.star_eq_conjTranspose,hu,norm_one] at h
  nlinarith [norm_nonneg (Paper.adjoint g)]

theorem actualAdjointConductanceLeTwo432 (g h:Paper.SU2):actualAdjointConductance432 g h≤2:=by
  unfold actualAdjointConductance432
  exact (norm_sub_le _ _).trans_eq (by rw [actualConductanceAdjointNormOne432,actualConductanceAdjointNormOne432];norm_num)

theorem actualAdjointConductanceTriangle432 (g h l:Paper.SU2):
    actualAdjointConductance432 g l≤actualAdjointConductance432 g h+actualAdjointConductance432 h l:=by
  unfold actualAdjointConductance432
  rw [show Paper.adjoint g-Paper.adjoint l=
    (Paper.adjoint g-Paper.adjoint h)+(Paper.adjoint h-Paper.adjoint l) by abel]
  exact norm_add_le _ _

theorem actualAdjointConductanceMul432 (g1 g2 h1 h2:Paper.SU2):
    actualAdjointConductance432 (g1*g2) (h1*h2)≤
      actualAdjointConductance432 g1 h1+actualAdjointConductance432 g2 h2:=by
  unfold actualAdjointConductance432
  rw [Paper.adjoint_mul,Paper.adjoint_mul]
  rw [show Paper.adjoint g1*Paper.adjoint g2-Paper.adjoint h1*Paper.adjoint h2=
    (Paper.adjoint g1-Paper.adjoint h1)*Paper.adjoint g2+
      Paper.adjoint h1*(Paper.adjoint g2-Paper.adjoint h2) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq
    (by rw [actualConductanceAdjointNormOne432,actualConductanceAdjointNormOne432,mul_one,one_mul]))

def actualSelectedMIDConductance432 (X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2))
    (e:ActualMidStoredLink432 N):ℝ:=
  actualAdjointConductance432 (X e) (Paper.fermionLinks UfineStar e)

theorem actualSelectedMIDConductanceBound432 (X:Paper.GaugeField N)
    (U UfineStar:Paper.GaugeField (N*2))(e:ActualMidStoredLink432 N):
    actualSelectedMIDConductance432 X UfineStar e≤
      min 2 (actualAdjointConductance432 (X e) (Paper.fermionLinks U e)+
        actualAdjointConductance432 (U (Paper.fineSite e.1,e.2))
          (UfineStar (Paper.fineSite e.1,e.2))+
        actualAdjointConductance432 (U (Paper.fineSite e.1+Paper.unitStep e.2,e.2))
          (UfineStar (Paper.fineSite e.1+Paper.unitStep e.2,e.2))) :=by
  apply le_min
  · exact actualAdjointConductanceLeTwo432 _ _
  · unfold actualSelectedMIDConductance432
    refine (actualAdjointConductanceTriangle432 _ (Paper.fermionLinks U e) _).trans ?_
    have hh:=actualAdjointConductanceMul432
      (U (Paper.fineSite e.1,e.2)) (U (Paper.fineSite e.1+Paper.unitStep e.2,e.2))
      (UfineStar (Paper.fineSite e.1,e.2)) (UfineStar (Paper.fineSite e.1+Paper.unitStep e.2,e.2))
    change actualAdjointConductance432 (Paper.fermionLinks U e)
      (Paper.fermionLinks UfineStar e)≤_ at hh
    linarith only [hh]

theorem actualSelectedMIDConductanceZero432 (X:Paper.GaugeField N)
    (U UfineStar:Paper.GaugeField (N*2))(e:ActualMidStoredLink432 N)
    (hClip:X e=Paper.fermionLinks U e)
    (h1:U (Paper.fineSite e.1,e.2)=UfineStar (Paper.fineSite e.1,e.2))
    (h2:U (Paper.fineSite e.1+Paper.unitStep e.2,e.2)=
      UfineStar (Paper.fineSite e.1+Paper.unitStep e.2,e.2)):
    actualSelectedMIDConductance432 X UfineStar e=0:=by
  unfold actualSelectedMIDConductance432 actualAdjointConductance432
  rw [hClip]
  simp [Paper.fermionLinks,h1,h2]

/-- Exact selected current original region numeric adjoint change.
No accidental equality used to define region ownership. -/
theorem actualSelectedMIDHybridConductance432
    (X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2))
    (regionOf:ActualMidStoredLink432 N→Option (Fin k))(j:Fin k)
    (e:ActualMidStoredLink432 N):
    actualAdjointConductance432
      (actualHybridMidField432 X (Paper.fermionLinks UfineStar) regionOf (j.val+1) e)
      (actualHybridMidField432 X (Paper.fermionLinks UfineStar) regionOf j.val e)=
      if regionOf e=some j then actualSelectedMIDConductance432 X UfineStar e else 0:=by
  by_cases h:regionOf e=some j
  · rw [if_pos h]
    unfold actualHybridMidField432 actualSelectedMIDConductance432 actualAdjointConductance432
    rw [h]
    simp only [Nat.lt_succ_self,if_pos,lt_irrefl,if_false]
    exact norm_sub_rev _ _
  · rw [if_neg h,actualHybridMidField_successive_eq432 X (Paper.fermionLinks UfineStar) regionOf j e h]
    simp [actualAdjointConductance432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualSelectedMIDConductanceBound432
#print axioms Step17Source.Occupied.Marked.actualSelectedMIDHybridConductance432
