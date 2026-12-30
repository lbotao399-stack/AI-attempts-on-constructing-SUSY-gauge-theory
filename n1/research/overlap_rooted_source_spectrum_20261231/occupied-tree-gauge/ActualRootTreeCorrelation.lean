import ActualRootTreeIntegral

/-! All literal mixed field labels and exact sampled normalization. No field/marker order change. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped BigOperators
variable (N : ℕ+)

theorem rootFrame_literalRenormWord {k : ℕ} (T : TreeField N)
    (U : Paper.GaugeField (N*2)) (Z : Matrix Paper.Field Paper.Field ℂ)
    (x : Fin k→Paper.Lattice N) (l : Fin k→Paper.Field) :
    literalRenormWord N Z x l (Paper.gaugeTransform (treeFrame N T) U)=
      literalRenormWord N Z x l U := by
  unfold literalRenormWord
  simp only [rootFrame_latticeField]

def treeIntegral (β : ℝ) (c : Paper.SU2→ℝ)
    (A : Paper.GaugeField (N*2)→Paper.Grassmann N) : ℂ :=
  ∫ V, ∫ F,(Paper.wilsonWeight β c (treeSlice N F V):ℂ)*
    Paper.berezin (Paper.gaussian (coarseKernel N V)*A (treeSlice N F V))
      ∂freeMeasure N ∂Paper.gaugeMeasure N

theorem actual_treeCorrelation {k : ℕ} (a β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k→Paper.Field)
    (f : (Fin k→Paper.Space)→ℂ) :
    Paper.latticeCorrelation (N:=N) a β c Z l f =
      ∑ x : Fin k→Paper.Lattice N,(a:ℂ)^(4*k)*f (fun j=>Paper.position a (x j))*
        (treeIntegral N β c (literalRenormWord N Z x l) /
          treeIntegral N β c (fun _=>1)) := by
  unfold Paper.latticeCorrelation
  apply Finset.sum_congr rfl
  intro x _
  rw [show (fun U=> (List.ofFn fun j=>∑ m,Z (l j) m • Paper.latticeField (x j) U m).prod) =
      literalRenormWord N Z x l from rfl]
  exact congrArg (fun z : ℂ=>(a:ℂ)^(4*k)*f (fun j=>Paper.position a (x j))*z)
    (actual_treeSlice_expectation N β hc _ (literalRenormWord_tame N Z x l)
      (fun T U=>rootFrame_literalRenormWord N T U Z x l))

end
end Step17Source.Occupied.HardTwo
