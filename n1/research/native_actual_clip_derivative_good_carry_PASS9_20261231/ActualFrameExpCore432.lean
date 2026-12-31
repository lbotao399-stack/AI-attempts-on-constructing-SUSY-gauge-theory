import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Exact four scalar/exp definitions moved, unchanged, from
ActualPhysicalStationaryFrame432. The full physical module imports
this core. No new definition of the physical Lie basis. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix

def actualFrameCosSeries (s:ℝ):ℝ:=
  ∑'j:ℕ,((-1:ℝ)^j*s^j)/(Nat.factorial (2*j):ℝ)

def actualFrameSincSeries (s:ℝ):ℝ:=
  ∑'j:ℕ,((-1:ℝ)^j*s^j)/(Nat.factorial (2*j+1):ℝ)

def actualFrameLie (v:Fin 3→ℝ):Mat2:=∑c,(v c:ℂ) • colorBasis c

/-- Entire no-sqrt-singularity exp on actual i-Pauli coordinates:
C(s)I+S(s)X(v), s=Σ v_c². Physical exp identity from the actual
Pauli square and convergent cos/sinc series, not arbitrary matrix. -/
def actualFrameExp (v:Fin 3→ℝ):Mat2:=
  let s:=∑c,v c^2
  (actualFrameCosSeries s:ℂ) • (1:Mat2)+(actualFrameSincSeries s:ℂ) • actualFrameLie v

end Step17Source.Occupied.HardTwo
