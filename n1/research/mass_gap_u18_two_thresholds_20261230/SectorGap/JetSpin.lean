import SectorGap.JetSymbol
import XuGap.ActualFiniteSU2OverlapU01

/-!
# Free Dirac symbols using the registered gamma matrices

Both chiralities are needed. No change of basis is made in the four
U01 axes. In the right spinor the second component comes first.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01
namespace SectorGap.Jet

def wave (p s : Four) : Four := fun a =>
  ∑ μ, ∑ β, gammaSpin μ a β * (p μ * s β)

def inL (u : Spinor) : Four := ![u 0,u 1,0,0]
def inR (v : Spinor) : Four := ![0,0,v 1,-v 0]

theorem left_block (p : Four) (u : Spinor) :
    wave p (inL u) = ![0,0,weyl p 1 1*u 0 - weyl p 0 1*u 1,
      weyl p 0 0*u 1 - weyl p 1 0*u 0] := by
  funext i
  fin_cases i <;> simp [wave,gammaSpin,Fin.sum_univ_four,weyl,inL] <;> ring

theorem right_block (p : Four) (v : Spinor) :
    wave p (inR v) = ![weyl p 0 0*v 1 - weyl p 0 1*v 0,
      weyl p 1 0*v 1 - weyl p 1 1*v 0,0,0] := by
  funext i
  fin_cases i <;> simp [wave,gammaSpin,Fin.sum_univ_four,weyl,inR] <;> ring

theorem wave_left (u v : Spinor) : wave (momentum u v) (inL u) = 0 := by
  rw [left_block]
  funext i
  fin_cases i <;> simp [at_momentum] <;> ring

theorem wave_right (u v : Spinor) : wave (momentum u v) (inR v) = 0 := by
  rw [right_block]
  funext i
  fin_cases i <;> simp [at_momentum] <;> ring

end SectorGap.Jet

#print axioms SectorGap.Jet.left_block
#print axioms SectorGap.Jet.right_block
#print axioms SectorGap.Jet.wave_left
#print axioms SectorGap.Jet.wave_right
