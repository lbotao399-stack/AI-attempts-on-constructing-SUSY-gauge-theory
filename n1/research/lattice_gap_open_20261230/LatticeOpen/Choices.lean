import LatticeOpen.Massless
import LatticeDag.Checks.MeanScalar
import LatticeMove.Reflected

/-!
# `Renorm` asks nothing about the scalar

With the exact mean value as scalar, all clauses of `Renorm` about the scalar are theorems. So `Renorm` can be satisfied as soon as the two maps are covariant, `X.R0` and `D.R` have
the same coefficients, and the plus bilinear has its label (`PlusClause`). At gluino mass 0 the two maps are one.

This does not say that the open leaves hold with this scalar.

Written by the Claude session of Li Botao's account (Anthropic, Opus 5.6) in its review of #2071. Only the last two paragraphs of this comment were added, and the two `#print axioms`
moved to `verify.py`.
-/

noncomputable section

open Filter GoT LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.BoundsSplit

namespace LatticeOpen

variable {tr : Trajectory}

/-- The reflection of the mean value, exactly on each lattice. -/
theorem scalarReflection_mean {D : Notes tr} (h : OneMap.Covariant D.R) (hθ : ∀ μ V, D.θ μ V = lrefl (μ - 1) V) : ScalarReflection D.mean := by
  refine Eventually.of_forall fun i V _ μ δ f hδ hin => ?_
  refine tendsto_const_nhds.congr fun N => ?_
  have box : LatticeMove.InBox (massless tr) i f := fun x hx ν => by
    have := hin (V, f) (by simp) x hx ν
    change |x ν| < tr.side i / 2
    linarith
  have e := LatticeMove.mean_frefl (tr := massless tr) i N (μ - 1) (OneMap.fam D.R V) (f := f) (g := reflT μ f)
    (fun x => by rw [sub_add_cancel]; rfl) box ((massless tr).β i N) ((massless tr).m i N)
  rw [← h.refl] at e
  have e' : meanScalar D.R i N (lrefl (μ - 1) V) (reflT μ f) = star (meanScalar D.R i N V f) := e
  change (0 : ℂ) = meanScalar D.R i N (D.θ μ V) (reflT μ f) - star (meanScalar D.R i N V f)
  rw [hθ, e', sub_self]

/-- The notes with the exact mean value as scalar, all homogeneous labels and the reflections of the labels. -/
def exact (D : Notes tr) : Notes tr := { D with z := meanScalar D.R, G := OneMap.homogeneous, θ := fun μ V => lrefl (μ - 1) V }

/-- **The scalar is a choice that can always be made.** What is left of `Renorm` are conditions on the coefficients. -/
theorem renorm_exact {P : Programme} {X : Xi.Auxiliary P} {D : Notes P.tr} (g : Grid D) (vac0 : ∀ i N, vac (massless P.tr) i N ≠ 0)
    (fields : OneMap.Covariant P.R) (notes : OneMap.Covariant D.R) (atZero : X.R0.ren = D.R.ren) (plus : OneMap.PlusClause X) : OneMap.Renorm X (exact D) where
  fields := fields
  notes := notes
  atZero := atZero
  generators := rfl
  reflection _ _ := rfl
  scalar _ e i N f := OneMap.meanScalar_odd notes e i N f
  linear := OneMap.meanScalar_linear D.R
  shift := ⟨scalarTranslation_mean (D := exact D) (LatticeMove.gridTranslation_raw (exact D) ⟨g.pos, g.sites, g.cells⟩),
    scalarReflection_mean (D := exact D) notes fun _ _ => rfl, scalarCentred_mean (D := exact D) (Eventually.of_forall fun i => Eventually.of_forall fun N => vac0 i N)⟩
  plus := plus

/-- The small torus for the programme at mass 0. -/
def auxAtZero {P : Programme} (X : Xi.Auxiliary P) (D : Notes P.tr) (l) : Xi.Auxiliary (atMassZero D l) :=
  { d := X.d, d_pos := X.d_pos, lattice := X.lattice, lattice_side := X.lattice_side, Z := X.Z, Z_pos := X.Z_pos, R0 := D.R, R0_massless := fun _ => rfl
    f := X.f, g := X.g, f_nonneg := X.f_nonneg, g_nonneg := X.g_nonneg, f_int := X.f_int, g_int := X.g_int, sep := X.sep }

/-- **At gluino mass 0** the choices `Renorm` and `Massless` can be made together: only covariance of one map and its plus label are asked. -/
theorem renorm_atMassZero {P : Programme} {X : Xi.Auxiliary P} {D : Notes P.tr} (o : Ordered.Fields P) (l) (g : Grid D) (notes : OneMap.Covariant D.R)
    (atZero : X.R0.ren = D.R.ren) (plus : OneMap.PlusClause X) :
    OneMap.Renorm (auxAtZero X D l) (exact (tr := massless P.tr) { D with R := D.R }) ∧
      Massless (atMassZero D l) (exact (tr := massless P.tr) { D with R := D.R }) ⟨Ordered.atZero o.R0, o.z0, Ordered.atZero o.R0, o.z0⟩ := by
  have p : OneMap.PlusClause (auxAtZero X D l) := by
    obtain ⟨c, c0, V, e, x⟩ := plus
    refine ⟨c, c0, V, e, fun i N => ?_⟩
    have y := x i N
    rw [atZero] at y
    exact y
  exact ⟨renorm_exact (P := atMassZero D l) (D := { D with R := D.R }) ⟨g.pos, g.sites, g.cells⟩ (LatticeMap.vacuumNonzero (atMassZero D l)) notes notes rfl p,
    ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩

end LatticeOpen
