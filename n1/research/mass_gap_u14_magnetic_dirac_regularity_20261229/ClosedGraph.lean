import Regularity.Complement

/-!
# Closed minimal graph, reduced coercivity and the Green identity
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


def diracClosure (s : Selection) (X Y : CellSpace) : Prop :=
  ∃ f g : ℕ → CellSpace, Tendsto f atTop (𝓝 X) ∧ Tendsto g atTop (𝓝 Y) ∧
    ∀ i, f i ∈ smoothDomain ∧ distribution s (f i) (g i)

theorem diracClosure.weak (h : diracClosure s X Y) : distribution s X Y := by
  obtain ⟨f,g,t,u,v⟩ := h
  intro w p
  have q := (t.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=cellOf (p.dirac s.ε)))).add
    (u.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=cellOf p)))
  exact tendsto_nhds_unique q (tendsto_const_nhds.congr fun i => ((v i).2 _ p).symm)

theorem diracClosure.green (h : diracClosure s U V) (g : distribution s X Y) :
    ⟪X,V⟫_ℂ + ⟪Y,U⟫_ℂ = 0 := by
  obtain ⟨f,z,t,u,v⟩ := h
  have q := ((tendsto_const_nhds (x:=X)).inner (𝕜:=ℂ) u).add
    ((tendsto_const_nhds (x:=Y)).inner (𝕜:=ℂ) t)
  exact tendsto_nhds_unique q (tendsto_const_nhds.congr fun i =>
    (g.skew_test (v i).1 (v i).2).symm)

theorem distribution.unique (h : distribution s X Y) (g : distribution s U Y)
    (b : X ∈ (continuumSpace s)ᗮ) (d : U ∈ (continuumSpace s)ᗮ) :
    X = U := by
  have a := h.sub g
  rw [sub_self,distribution_zero] at a
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal _ _).mp (Submodule.sub_mem _ b d) _ a))

theorem reduced_difference
    (a : X ∈ smoothDomain) (b : X ∈ (continuumSpace s)ᗮ) (h : distribution s X Y)
    (c : U ∈ smoothDomain) (d : U ∈ (continuumSpace s)ᗮ) (g : distribution s U V) :
    s.ε/96 * dist X U ≤ dist Y V := by
  rw [dist_eq_norm,dist_eq_norm]
  exact smooth_estimate (smoothDomain.sub_mem a c) (Submodule.sub_mem _ b d) (h.sub g)

theorem reduced_cauchy {f g : ℕ → CellSpace}
    (h : ∀ i, f i ∈ smoothDomain ∧ f i ∈ (continuumSpace s)ᗮ ∧ distribution s (f i) (g i))
    (q : CauchySeq g) : CauchySeq f := by
  have p := s.shift.1
  have z : 0 < s.ε/96 := by positivity
  apply Metric.cauchySeq_iff.mpr
  intro ε t
  obtain ⟨N,u⟩ := Metric.cauchySeq_iff.mp q _ (mul_pos z t)
  refine ⟨N,fun i a j b => ?_⟩
  have l := reduced_difference (h i).1 (h i).2.1 (h i).2.2 (h j).1 (h j).2.1 (h j).2.2
  by_contra! c
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left c z.le)) (l.trans_lt (u i a j b))

#print axioms XuGap.MagneticGrid.Regularity.diracClosure
#print axioms XuGap.MagneticGrid.Regularity.diracClosure.weak
#print axioms XuGap.MagneticGrid.Regularity.diracClosure.green
#print axioms XuGap.MagneticGrid.Regularity.distribution.unique
#print axioms XuGap.MagneticGrid.Regularity.reduced_difference
#print axioms XuGap.MagneticGrid.Regularity.reduced_cauchy

end XuGap.MagneticGrid.Regularity
