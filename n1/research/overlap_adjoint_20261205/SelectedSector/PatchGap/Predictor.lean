import PatchGap.Orders
import PatchGap.Stability

/-! The two physical frame patches and every connector, evaluated on one and the same field. The tangent differentiates each occurrence of the marked stored link. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]

structure Predictor (n : ℕ) [NeZero n] (S T J K I : Type) [Fintype J] [Fintype K]
    [Fintype I] where
  l : Fan n S J
  r : Fan n T K
  b : Bond S T I
  conn : I → List Step
  ends : ∀ i, endSigned (l.site (b.left i)) (conn i) = r.site (b.right i)

variable (p : Predictor n S T J K I) (V : Config n) (z : Coordinate n)

def Predictor.run (i : I) := letters (p.l.site (p.b.left i)) (p.conn i)
def Predictor.input (V : Config n) : Input S T I :=
  (p.l.inputs V,p.r.inputs V,fun i => word V (p.run i)-1)
def Predictor.diff (V : Config n) (z : Coordinate n) : Input S T I :=
  (p.l.variation V z,p.r.variation V z,fun i => linear V z (p.run i))
def Predictor.read (V : Config n) (c : Fin 3) (z : Coordinate n) :=
  p.b.read (p.input V) (p.diff V z) c
def Predictor.flat :=
  rootedBond p.l.site p.r.site p.l.route p.r.route p.l.w p.r.w
    p.b.r p.b.s p.b.left p.b.right p.conn p.b.w

omit [Fintype S] [Fintype T] in
theorem Predictor.origin : p.input 1 = 0 := by
  simp only [input,Fan.origin,flat_word,sub_self]
  rfl

theorem Predictor.input_line :
    HasDerivAt (fun t => p.input (vary V z t)) (p.diff V z) 0 :=
  (p.l.line V z).prodMk ((p.r.line V z).prodMk
    (hasDerivAt_pi.mpr fun i => (word_deriv V z (p.run i)).sub_const _))

theorem Predictor.flat_read (c : Fin 3) : p.read 1 c z = p.flat (spike c z) := by
  simp only [read,origin,Bond.flat_read,diff,Fan.response,run,flat_signed,flat,rootedBond]

theorem Predictor.mean_real : realQuaternion (p.b.mean (p.input V)) := by
  refine p.b.mean_real ?_
  intro i
  simp only [input,add_sub_cancel]
  exact word_group V _

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Predictor
#print axioms XuGap.PatchGap.Predictor.run
#print axioms XuGap.PatchGap.Predictor.input
#print axioms XuGap.PatchGap.Predictor.diff
#print axioms XuGap.PatchGap.Predictor.read
#print axioms XuGap.PatchGap.Predictor.flat
#print axioms XuGap.PatchGap.Predictor.origin
#print axioms XuGap.PatchGap.Predictor.input_line
#print axioms XuGap.PatchGap.Predictor.flat_read
#print axioms XuGap.PatchGap.Predictor.mean_real
