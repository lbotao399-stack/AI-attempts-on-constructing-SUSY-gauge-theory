import LatticeDag.SameLimit
import LatticeDag.Scalar

/-!
# The choice of the renormalizations

`Renorm` lists what is asked of the renormalizations `P.R` and `D.R`. They are data: `final_of_leaves` takes any pair with these properties. That the maps of the
notes can be chosen so is not proved here in full: `exists_levels` makes them covariant for all dimensions, `plus` is MG Twisted pair (2).
-/

noncomputable section

open Filter LatticeGap LatticeDag.Symmetry

namespace LatticeDag.OneMap

/-- The label of the plus bilinear goes to `Z` times the bare bilinear, exactly, on each lattice, at mass zero. The factor `c` is there because `Z` is positive and the name `φ` may carry a phase. A label is a polynomial modulo
those that vanish on all smooth fields; no field equation is used.
Source: MG Twisted pair (2), "the exact identity": the field with the reference vector `G_N v_+` (OA Running witness (15)) is a positive number times the bare bilinear, and the vectors converge
to a nonzero vector, so this field may stand for the label. The number that the notes remove from the bilinear (contact) is removed here with the mean value.
So `X.Z` is the exact factor of this field. -/
def PlusClause {P : Programme} (X : Xi.Auxiliary P) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ V : Label, V.1 = c • classicalZero.mkQ Xi.plusRaw ∧ Xi.PlusExact X V

/-- A renormalization is covariant if its coefficients are. They do not depend on the mass or on the coupling. -/
theorem covariant_of_ren {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'} (e : R'.ren = R.ren) (h : Covariant R) :
    Covariant R' := by
  have k : ∀ V, fam R' V = fam R V := fun V => by funext i N; change R'.ren i N V = R.ren i N V; rw [e]
  exact ⟨fun μ V => by rw [k, k, h.refl], fun V => by rw [k, k, h.par]⟩

/-- **Choice, not a theorem.** `P.R` and the renormalization `D.R` at mass 0 commute with the reflections and with parity. The map of #1905, Lemma 1, can be made so
(`exists_levels`, with the ordered map of the notes beside it). That `P.R` has all fields is not a clause here: the replacing label depends on the
selection, so it is the leaf `Derivatives`. The coefficients on each lattice are chosen before any selection. They use projections that commute with parity and the
reflections (`exists_proj`); where the notes have no field yet (coarse cutoffs, small periods) bare polynomials are used, piece by piece in the dimension, so that the map stays linear. `X.R0` has the coefficients of `D.R`: both are the fields at mass 0 (MG Periodic functional §1). Without `atZero` nothing but `plus` ties `X.R0` to
the other data at positive mass, and the inner node `Xi.MassZero` is false for a wrong one, for example for one that is 0 on all other labels.
If `P.tr` has mass 0, one may take the coefficients of `P.R` for `D.R` (`covariant_of_ren`). For positive mass `P.R` has further subtractions of lower dimension, so there
the two are chosen one after the other; the leaf `MassComparisonO` ties them. `plus` ties the scalar `X.Z` to the fields; in dimension 3 the 2 x 2 mixing of the two chiralities is inverted for it; nothing is asked of `P.R` there, because `MassComparisonO` gives it.
`shift`: the scalar `D.z` is free data, and the leaves about `D` are false for a wrong one, so what they need of it is stated here
(`Scalar.lean`); the notes have it for their averaged scalar. -/
structure Renorm {P : Programme} (X : Xi.Auxiliary P) (D : BoundsSplit.Notes P.tr) : Prop where
  fields : Covariant P.R
  notes : Covariant D.R
  atZero : X.R0.ren = D.R.ren
  generators : D.G = homogeneous
  reflection : ∀ μ V, D.θ μ V = lrefl (μ - 1) V
  scalar : ∀ V, lpar V = -V → ∀ i N f, D.z i N V f = 0
  linear : ∀ i N V, IsLinearMap ℂ (D.z i N V)
  shift : BoundsSplit.ScalarConditions D
  plus : PlusClause X

/-- `X.R0` is covariant, because its coefficients are those of `D.R`. -/
theorem Renorm.periodic {P : Programme} {X : Xi.Auxiliary P} {D : BoundsSplit.Notes P.tr} (h : Renorm X D) : Covariant X.R0 :=
  covariant_of_ren h.atZero h.notes

theorem Renorm.conventions {P : Programme} {X : Xi.Auxiliary P} {D : BoundsSplit.Notes P.tr} (h : Renorm X D) : BoundsSplit.Conventions D :=
  conventions_of_covariant h.notes h.generators h.reflection h.scalar h.linear

end LatticeDag.OneMap
