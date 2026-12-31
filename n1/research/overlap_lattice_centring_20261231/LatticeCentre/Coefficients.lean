import LatticeCentre.Recover

/-! The site-independent coefficients of LatticeOpen.Scalar. Both the
coefficient mirror rule and the centring hypothesis can now be omitted.
This construction returns Renorm, which asks only for limiting reflection. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

open LatticeDag.Symmetry LatticeDag.OneMap LatticeOpen LatticeMove
open LatticeDag.FieldNodes LatticeDag.Construct

/-- Compare LatticeOpen.AveragedRenorm at fixed X, D and k. -/
structure Averaged {P : Programme} (X : Xi.Auxiliary P) (D : Notes P.tr)
    (k : ℕ → ℕ → Label → List (Fin 4) →₀ ℂ) : Prop where
  fields : OneMap.Covariant P.R
  notes : OneMap.Covariant D.R
  atZero : X.R0.ren = D.R.ren
  generators : D.G = OneMap.homogeneous
  reflection : ∀ μ V, D.θ μ V = lrefl (μ - 1) V
  scalar : ∀ i N V f, D.z i N V f = num (massless P.tr) i N (k i N V) f
  odd : ∀ V, lpar V = -V → ∀ i N, k i N V = 0
  plus : OneMap.PlusClause X

variable {P : Programme} {X : Xi.Auxiliary P} {D : Notes P.tr} {o : Ordered.Fields P}
  {n : Names} {op : Selection P.R → Moves} {k : ℕ → ℕ → Label → List (Fin 4) →₀ ℂ}

theorem forget (a : AveragedRenorm X D k) : Averaged X D k :=
  ⟨a.fields, a.notes, a.atZero, a.generators, a.reflection, a.scalar, a.odd, a.plus⟩

/-- Apply the translation calculation of LatticeOpen.AveragedRenorm.renorm
to the same k before the missing analytic fields are reconstructed. -/
theorem averaged (g : Grid D) (h : Averaged X D k) : Reduced X D where
  fields := h.fields
  notes := h.notes
  atZero := h.atZero
  generators := h.generators
  reflection := h.reflection
  scalar V e i N f := by rw [h.scalar, h.odd V e]; simp [num]
  linear i N V := by
    rw [show D.z i N V = num (massless P.tr) i N (k i N V) from funext (h.scalar i N V)]
    exact num_linear i N _
  translation := by
    refine Eventually.of_forall fun i V _ δ q hδ => ?_
    filter_upwards [g.sites] with N ⟨m, hm⟩ f a b
    rw [h.scalar, h.scalar]
    exact num_translate (tr := massless P.tr) i N (k i N V) (fun μ => m * q (μ + 1))
      (fun x => by rw [← gridVec_eq D hm q]; rfl)
      (inBox_of_inside hδ a (List.mem_singleton_self _))
      (inBox_of_inside hδ b (List.mem_singleton_self _))
  plus := h.plus

theorem averaged_zero (g : Grid D) (h : Averaged X D k) (b : MasslessLeaves P op D X n o) :
    Renorm X D := (zero_iff g b).mp (averaged g h)

theorem averaged_residual (g : Grid D) (h : Averaged X D k) (b : OpenLeaves P op D X n o) :
    Renorm X D := (residual_iff g b).mp (averaged g h)

end LatticeCentre

#print axioms LatticeCentre.forget
#print axioms LatticeCentre.averaged
#print axioms LatticeCentre.averaged_zero
#print axioms LatticeCentre.averaged_residual
