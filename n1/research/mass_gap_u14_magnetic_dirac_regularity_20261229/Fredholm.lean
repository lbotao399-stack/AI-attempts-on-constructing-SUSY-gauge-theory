import Regularity.ClosedGraph

/-!
# Full solvability off the four modes and the maximal equals minimal graph theorem
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory

open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
open XuGap.NativePTransitions947 (Vec)
open XuGap.NativeGridCells947 (unitMeasure)
open Submodule
variable {s : Selection} {X Y U V : CellSpace} {u v : Vec → Fiber}


theorem reduced_solution (t : Y ∈ (continuumSpace s)ᗮ) :
    ∃ X ∈ (continuumSpace s)ᗮ, diracClosure s X Y ∧ s.ε/96*‖X‖ ≤ ‖Y‖ := by
  have h : Y ∈ closure (smoothImage s : Set CellSpace) := by
    rw [←Submodule.topologicalClosure_coe,range_closure]
    exact t
  obtain ⟨g,u,p⟩ := mem_closure_iff_seq_limit.mp h
  choose f v a b using fun i => smooth_preimage (s:=s) (Y:=g i) (u i)
  have c := reduced_cauchy (s:=s) (f:=f) (g:=g) (fun i => ⟨v i,a i,b i⟩) p.cauchySeq
  obtain ⟨X,q⟩ := cauchySeq_tendsto_of_complete c
  have e : X ∈ (continuumSpace s)ᗮ :=
    (Submodule.isClosed_orthogonal _).mem_of_tendsto q (Eventually.of_forall a)
  refine ⟨X,e,⟨f,g,q,p,fun i => ⟨v i,b i⟩⟩,?_⟩
  exact le_of_tendsto_of_tendsto (q.norm.const_mul _) p.norm
    (Eventually.of_forall fun i => smooth_estimate (v i) (a i) (b i))

theorem distribution.reduced (h : distribution s X Y) :
    distribution s (X-limitingProjection s X) Y := by
  simpa only [sub_zero] using h.sub (distribution_zero.mpr (projected_kernel s X))

theorem distribution.bound (h : distribution s X Y) :
    s.ε/96 * ‖X-limitingProjection s X‖ ≤ ‖Y‖ := by
  obtain ⟨U,t,g,b⟩ := reduced_solution h.perp
  rw [h.reduced.unique g.weak (reduced_perp _ _) t]
  exact b

theorem maximal_minimal (s : Selection) (X Y : CellSpace) :
    distribution s X Y ↔ diracClosure s X Y := by
  refine ⟨fun h => ?_,diracClosure.weak⟩
  obtain ⟨U,t,g,_⟩ := reduced_solution h.perp
  have e := h.reduced.unique g.weak (reduced_perp _ _) t
  rw [←e] at g
  obtain ⟨f,z,q,u,v⟩ := g
  have k := projected_kernel s X
  refine ⟨fun i => f i + limitingProjection s X,z,?_,u,?_⟩
  · simpa only [sub_add_cancel] using q.add_const (limitingProjection s X)
  intro i
  refine ⟨smoothDomain.add_mem (v i).1 (core_representative k),?_⟩
  simpa only [add_zero] using (v i).2.add (distribution_zero.mpr k)

theorem distribution.green (h : distribution s X Y) (a : distribution s U V) :
    ⟪X,V⟫_ℂ + ⟪Y,U⟫_ℂ = 0 :=
  ((maximal_minimal s U V).mp a).green h

theorem fredholm (s : Selection) (Y : CellSpace) :
    Y ∈ (continuumSpace s)ᗮ ↔ ∃! X : CellSpace, X ∈ (continuumSpace s)ᗮ ∧
      distribution s X Y := by
  constructor
  · intro t
    obtain ⟨X,x,g,_⟩ := reduced_solution t
    exact ⟨X,⟨x,g.weak⟩,fun _ a => a.2.unique g.weak a.1 x⟩
  rintro ⟨_,⟨_,h⟩,_⟩
  exact h.perp

#print axioms XuGap.MagneticGrid.Regularity.reduced_solution
#print axioms XuGap.MagneticGrid.Regularity.distribution.reduced
#print axioms XuGap.MagneticGrid.Regularity.distribution.bound
#print axioms XuGap.MagneticGrid.Regularity.maximal_minimal
#print axioms XuGap.MagneticGrid.Regularity.distribution.green
#print axioms XuGap.MagneticGrid.Regularity.fredholm

end XuGap.MagneticGrid.Regularity
