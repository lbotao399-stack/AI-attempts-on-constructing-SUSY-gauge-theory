import TraceSpin.Vacuum

/-! The top of the doublet is fixed under the full spin group. Its field and every rotated field annihilate the vacuum. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry
open LatticeDag.RingSplit
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
namespace TraceSpin

variable {T : Theory}

theorem top_fixed (al : LabelAlgebraT T) (sp : ChargeSpinT T)
    {v : T.L} (s : ∀ g, T.rot g v = v) (g : SL2 × SL2) :
    T.rot g (top T v) = top T v := by
  obtain ⟨A,B⟩ := g
  have e := (B⁻¹).property
  rw [Matrix.det_fin_two] at e
  have n : T.δb 1 (T.δb 0 v) = -T.δb 0 (T.δb 1 v) := eq_neg_of_add_eq_zero_left (al.antib 1 0 v)
  simp only [top,Module.End.mul_apply,sp.spinb,s,map_sum,map_add,map_smul,Fin.sum_univ_two,
    bzero al,n,smul_zero,zero_add,add_zero]
  calc
    _ = ((B⁻¹).1 0 0 * (B⁻¹).1 1 1 - (B⁻¹).1 0 1 * (B⁻¹).1 1 0) • (T.δb 0 (T.δb 1 v)) := by module
    _ = _ := by rw [e,one_smul]

theorem silent_top (h : ThreeT T) (al : LabelAlgebraT T) (sp : ChargeSpinT T)
    (ca : ChargeActionT T)
    (der : ∀ i μ V, T.δ i (T.der μ V) = T.der μ (T.δ i V))
    (co : ∀ i, ∑ μ, T.der μ (T.J μ i) = 0)
    (v : T.L) (s : ∀ g, T.rot g v = v) (d : ∀ k, residual T T.r k = T.δb k v) :
    ∀ g f, T.field (T.rot g (top T v)) f T.Ω = 0 := by
  intro g f
  rw [top_fixed al sp s]
  exact annihilates ca (returning h al der co v d) f

end TraceSpin

#print axioms TraceSpin.top_fixed
#print axioms TraceSpin.silent_top
