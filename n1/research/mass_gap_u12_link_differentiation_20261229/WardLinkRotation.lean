import XuGap.WardMatrices
import XuGap.ActualU1GaugeContinuityU01

/-!
# Differentiation of the original plaquette and the adjoint transport
-/

noncomputable section
open Filter
open scoped Topology Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
namespace XuGap.Measured

structure LinkRotation (n : ℕ) where
  g : ℝ → Config n
  zero : g 0 = 1
  shift : ∀ s t, g (s+t) = g s * g t
  path : Continuous g
  generator : Link n → Mat2
  tangent : ∀ i, HasDerivAt (fun t => fundamental (g t i)) (generator i) 0

variable {n : ℕ} (R : LinkRotation n)

def LinkRotation.flow : LinkFlow (Config n) where
  move := fun t U => R.g t * U
  zero := by intro U; rw [R.zero,one_mul]
  shift := by intro s t U; rw [R.shift,mul_assoc]
  path := fun _ => R.path.mul continuous_const

theorem along_link (U : Config n) (l : Link n) :
    Along R.flow (fun V => fundamental (V l)) U := by
  have hc : Continuous (fun V : Config n => fundamental (V l)) :=
    fundamental_continuous.comp (continuous_apply l)
  have hd : Continuous (fun V : Config n => R.generator l * fundamental (V l)) :=
    (continuous_const (y := R.generator l)).mul hc
  refine along_of_field (T := R.flow) (x := U) (f := fun V => fundamental (V l))
    (d := fun V : Config n => R.generator l * fundamental (V l))
    hc.continuousAt hd.continuousAt ?_
  apply Eventually.of_forall
  intro V
  change HasDerivAt (fun t => fundamental (R.g t l) * fundamental (V l))
    (R.generator l * fundamental (V l)) 0
  exact (R.tangent l).mul_const (fundamental (V l))

theorem along_color (U : Config n) (l : Link n) (i j : Fin 3) :
    Along R.flow (fun V => adjColor (V l) i j) U := by
  have h := along_link R U l
  exact (along_const (-(1/2:ℝ))).times
    ((((along_const (colorBasis i)).times h).times (along_const (colorBasis j))).times
      h.adjoint).trace

variable [NeZero n]

theorem along_plaquette (U : Config n) (x : Site n) (μ ν : Fin 4) :
    Along R.flow (fun V => plaquette V x μ ν) U :=
  (((along_link R U (x,μ)).times (along_link R U (advance x μ,ν))).times
    (along_link R U (advance x ν,μ)).adjoint).times (along_link R U (x,ν)).adjoint

#print axioms XuGap.Measured.LinkRotation
#print axioms XuGap.Measured.LinkRotation.flow
#print axioms XuGap.Measured.along_link
#print axioms XuGap.Measured.along_color
#print axioms XuGap.Measured.along_plaquette

end XuGap.Measured
