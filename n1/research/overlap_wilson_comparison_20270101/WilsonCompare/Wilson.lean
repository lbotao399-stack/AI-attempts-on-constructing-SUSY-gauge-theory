import WilsonCompare.Carrier

/-! Comparison across arbitrary finite Wilson carriers by a single approximate unitary intertwiner. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I : Type} [Fintype I] [DecidableEq I]

def Tight (W : WilsonFrame I) : Prop :=
  ∀ i j : Fin 4, i < j → Switch (W.T i) (W.T j) (1/48)

variable {W : WilsonFrame I}

theorem Tight.small (a : Tight W) : Small W :=
  fun i j p => (a i j p).trans (by norm_num)

variable [Nonempty I]

theorem Tight.gram (a : Tight W) : Gram W.H (5/8) := by
  refine ⟨W.H_star,W.gramSum,W.H^2 - 1 - W.gramSum,W.gramSum_psd,W.gramSum_norm,
    (W.H_square_error a).trans (by norm_num),?_⟩
  abel

theorem close {V : WilsonFrame I} (b : Tight V) (a : Tight W)
    (h : ‖V.H - W.H‖ ≤ 1/2) :
    signIndex V.H = signIndex W.H := near b.gram a.gram h

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {V : WilsonFrame J}

theorem transfer (U : Matrix J I ℂ) (src : Uᴴ * U = 1) (dst : U * Uᴴ = 1)
    (a : Tight W) (b : Tight V) (e : ‖V.H * U - U * W.H‖ ≤ 1/2) :
    signIndex V.H = signIndex W.H :=
  compare ⟨src,dst⟩ a.gram b.gram e

end WilsonCompare

#print axioms WilsonCompare.Tight.small
#print axioms WilsonCompare.Tight.gram
#print axioms WilsonCompare.close
#print axioms WilsonCompare.transfer
