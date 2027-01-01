import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Finite numerical calculation used only to re-enter the original
actual old selected physical patch perturbation. Both matrices
on the same literal finite row/column sets; no new law. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators
variable {G J:Type}[Fintype G][DecidableEq G]

theorem actualOldFiniteLocalPerturbedRows432
    (B F:Matrix J G ℝ)(rows:Finset J)(cols:Finset G)
    (v:G→ℝ)(Krow Kcol:ℕ)(δ:ℝ)(hδ:0≤δ)
    (hrow:rows.card≤Krow)(hcol:cols.card≤Kcol)
    (hOutside:∀j∈rows,∀q∉cols,(B-F) j q=0)
    (hDiff:∀j∈rows,∀q∈cols,|(B-F) j q|≤δ):
    (∑j∈rows,((F*ᵥv) j)^2)≤
      2*(∑j∈rows,((B*ᵥv) j)^2)+
      2*(Krow:ℝ)*(Kcol:ℝ)*δ^2*(∑q∈cols,(v q)^2):=by
  classical
  let D:=B-F
  let V:ℝ:=∑q∈cols,(v q)^2
  have hV:0≤V:=Finset.sum_nonneg (fun q _=>sq_nonneg _)
  have hOne (j:J)(hj:j∈rows):((D*ᵥv) j)^2≤(Kcol:ℝ)*δ^2*V:=by
    have he:((D*ᵥv) j)=∑q∈cols,D j q*v q:=by
      unfold Matrix.mulVec dotProduct
      exact (Finset.sum_subset (Finset.subset_univ cols) (by
        intro q _ hq
        change D j q*v q=0
        rw [show D j q=0 from hOutside j hj q hq,zero_mul])).symm
    have hS:∑q∈cols,(D j q)^2≤(Kcol:ℝ)*δ^2:=by
      calc
        _≤∑q∈cols,δ^2:=by
          apply Finset.sum_le_sum
          intro q hq
          have hh:=hDiff j hj q hq
          have hsq:=mul_le_mul hh hh (abs_nonneg _) hδ
          simpa only [←pow_two,sq_abs] using hsq
        _=(cols.card:ℝ)*δ^2:=by simp
        _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hcol) (sq_nonneg _)
    rw [he]
    exact (Finset.sum_mul_sq_le_sq_mul_sq cols (D j) v).trans
      (mul_le_mul_of_nonneg_right hS hV)
  have hSum:∑j∈rows,((D*ᵥv) j)^2≤(Krow:ℝ)*(Kcol:ℝ)*δ^2*V:=by
    calc
      _≤∑j∈rows,(Kcol:ℝ)*δ^2*V:=Finset.sum_le_sum (fun j hj=>hOne j hj)
      _=(rows.card:ℝ)*((Kcol:ℝ)*δ^2*V):=by simp
      _≤(Krow:ℝ)*((Kcol:ℝ)*δ^2*V):=mul_le_mul_of_nonneg_right (by exact_mod_cast hrow) (by positivity)
      _=_:=by ring
  calc
    _≤∑j∈rows, (2*((B*ᵥv) j)^2+2*((D*ᵥv) j)^2):=by
      apply Finset.sum_le_sum
      intro j hj
      have hh:((D*ᵥv) j)=((B*ᵥv) j)-((F*ᵥv) j):=by
        dsimp [D];rw [Matrix.sub_mulVec];rfl
      rw [hh]
      nlinarith [sq_nonneg (2*((B*ᵥv) j)-((F*ᵥv) j))]
    _=2*(∑j∈rows,((B*ᵥv) j)^2)+2*(∑j∈rows,((D*ᵥv) j)^2):=by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _≤2*(∑j∈rows,((B*ᵥv) j)^2)+2*((Krow:ℝ)*(Kcol:ℝ)*δ^2*V):=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hSum (by norm_num:0≤(2:ℝ)))
    _=_:=by dsimp [V];ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldFiniteLocalPerturbedRows432
