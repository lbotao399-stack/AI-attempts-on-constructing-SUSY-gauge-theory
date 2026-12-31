import SectorGap.MeanSmear
import LatticeSymm.Data
import SectorGap.ContactBridge

/-!
# One averaged prescription at mass zero

Use the actual mean for every label. The same coefficients give
the site sum, reflection, parity and centering. The two explicit
current columns and the scalar use the same map.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Symmetry
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.NameList LatticeDag.Construct
open Recon.Quarter LatticeOpen
namespace SectorGap.SiteMean

variable {P : Programme} (X : Auxiliary P)

def notes (r : ℝ) : Notes P.tr where
  R := Ordered.atZero X.R0
  z := meanScalar (Ordered.atZero X.R0)
  G := OneMap.homogeneous
  θ μ := lrefl (μ-1)
  a₀ := r

theorem exact_value (r : ℝ) (i N : ℕ) (V : Label) (f : Test) :
    (notes X r).z i N V f = num (massless P.tr) i N (coeff (Ordered.atZero X.R0) i N V) f :=
  sum_rule (Ordered.atZero X.R0) i N V f

theorem single_zero (r : ℝ) (i N : ℕ) (V : Label) (f : Test) :
    wordVal (Ordered.atZero X.R0) (notes X r).z i N [(V,f)] = 0 := by
  rw [wordVal_single _ _ (LatticeDag.Split.vac_ne (massless P.tr) _ _)]
  exact sub_self _

theorem centre (r : ℝ) : ScalarCentred (notes X r) :=
  scalarCentred_mean (D := notes X r)
    (Eventually.of_forall fun i => Eventually.of_forall fun N => LatticeDag.Split.vac_ne (massless P.tr) i N)

theorem scalars (r : ℝ) (h : OneMap.Covariant (Ordered.atZero X.R0)) (p : OneMap.PlusClause X) :
    LatticeSymm.Scalars X (notes X r) (coeff (Ordered.atZero X.R0)) where
  atZero := rfl
  generators := rfl
  reflection _ _ := rfl
  scalar := exact_value X r
  odd := odd (Ordered.atZero X.R0) h
  mirror := reflected (Ordered.atZero X.R0) h
  centred := centre X r
  plus := p

def chosen (n : Names) (V : Label) (s t : ℂ) :=
  LatticeSymm.names s t { n with φ := V }

/-- The reference for the small torus and the chiral label on the
large torus are literally the same vector. -/
theorem assemble (r : ℝ) (n : Names) (s t : ℂ) (V : Label)
    (p : LatticeDag.Xi.PlusExact X V) (e : ∃ c : ℂ, c ≠ 0 ∧ V.1 = c • classicalZero.mkQ plusRaw)
    (same : P.R.ren = X.R0.ren)
    (q : QuarterCovariant P.R) (time : LatticeSymm.TimeFlip P.R)
    (hR : ∀ μ, n.R μ ∈ Label.dim 6)
    (hδ : ∀ α j, ∀ W ∈ Label.dim j, n.δ α W ∈ Label.dim (j+1)) :
    AveragedRenorm X (notes X r) (coeff (Ordered.atZero X.R0)) ∧ ListConditions (chosen n V s t) ∧
      QuarterConditions P.R (chosen n V s t) := by
  obtain ⟨c,hc,hV⟩ := e
  have cov := (LatticeSymm.covariant_iff q).mpr time
  have cv : OneMap.Covariant (Ordered.atZero X.R0) := OneMap.covariant_of_ren same.symm cov
  have a := scalars X r cv ⟨c,hc,V,hV,p⟩
  have dim : V ∈ Label.dim 6 := by
    have eq : V = c • plusLabel := Subtype.ext hV
    rw [eq]
    exact Submodule.smul_mem _ _ plusLabel_dim
  exact LatticeSymm.core_iff.mp
    ⟨LatticeSymm.explicit_core (n := {n with φ := V}) s t a q time ⟨c,hc,hV⟩ dim hR hδ, cv⟩

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.exact_value
#print axioms SectorGap.SiteMean.single_zero
#print axioms SectorGap.SiteMean.centre
#print axioms SectorGap.SiteMean.scalars
#print axioms SectorGap.SiteMean.assemble
