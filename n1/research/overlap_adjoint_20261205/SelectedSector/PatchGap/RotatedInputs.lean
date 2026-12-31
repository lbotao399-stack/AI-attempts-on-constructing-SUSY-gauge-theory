import PatchGap.RotatedLine

/-! Both frames see the same physical coordinate of the same fine configuration. The sum over the input color acts on the complete triple of path arrays. -/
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
variable (p : Predictor n S T J K I) (V : Config n) (z : Coordinate n)
open Filter Topology
open ActualU1GaugeAdmissionU01
variable (g : Site n → SU2)

def Predictor.turned (V : Config n) (z : Coordinate n) (g : Site n → SU2) :=
  ∑ i, rot (g z.1.1) i z.2 • p.diff (gauge g V) (z.1,i)

theorem Predictor.turned_line :
    HasDerivAt (fun t => p.input (gauge g (vary V z t))) (p.turned V z g) 0 := by
  have a := p.l.rotated_line g V z
  have k := p.r.rotated_line g V z
  have c : HasDerivAt (fun t i => word (gauge g (vary V z t)) (p.run i)-1)
      (fun i => ∑ j, rot (g z.1.1) j z.2 • linear (gauge g V) (z.1,j) (p.run i)) 0 :=
    hasDerivAt_pi.mpr fun i => (rotated_line g V z _ (p.conn i)).sub_const _
  have e : p.turned V z g =
      (∑ i, rot (g z.1.1) i z.2 • p.l.variation (gauge g V) (z.1,i),
       ∑ i, rot (g z.1.1) i z.2 • p.r.variation (gauge g V) (z.1,i),
       fun i => ∑ j, rot (g z.1.1) j z.2 • linear (gauge g V) (z.1,j) (p.run i)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [turned,Prod.fst_sum,Prod.smul_fst,diff]
    · simp only [turned,Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,diff]
    funext i
    simp only [turned,Prod.snd_sum,Prod.smul_snd,diff,Finset.sum_apply,Pi.smul_apply]
  rw [e]
  exact a.prodMk (k.prodMk c)

theorem Predictor.turned_read (c : Fin 3) :
    p.b.read (p.input (gauge g V)) (p.turned V z g) c =
      ∑ i, rot (g z.1.1) i z.2 * p.read (gauge g V) c (z.1,i) := by
  simp only [read,← Bond.row_apply,turned,map_sum,map_smul,smul_eq_mul]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Predictor.turned
#print axioms XuGap.PatchGap.Predictor.turned_line
#print axioms XuGap.PatchGap.Predictor.turned_read
