import LatticeOpen.Scalar
import LatticeSymm.Generators
import LatticeSymm.Names

/-! Data for the original averaged roots of LatticeOpen. We work with their
maps and labels themselves. There is no change of representative or of scalar. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm


open Filter LatticeDag.BoundsSplit LatticeDag.Construct LatticeDag.NameList LatticeOpen

/-- The one antilinear generator on the lattice time axis. -/
def TimeFlip {tr : Trajectory} (R : Renormalization tr) : Prop :=
  ∀ V, fam R (lrefl 3 V) = frefl 3 (fam R V)

theorem covariant_iff {tr : Trajectory} {R : Renormalization tr} (h : QuarterCovariant R) :
    Covariant R ↔ TimeFlip R :=
  ⟨fun c => c.refl 3, time_planes R (h 3)⟩

/-- The original scalar, map and bilinear clauses apart from covariance.
The analytic scalar bound is kept here. -/
structure Scalars {P : Programme} (X : Xi.Auxiliary P) (D : BoundsSplit.Notes P.tr)
    (k : ℕ → ℕ → Label → List (Fin 4) →₀ ℂ) : Prop where
  atZero : X.R0.ren = D.R.ren
  generators : D.G = OneMap.homogeneous
  reflection : ∀ μ V, D.θ μ V = lrefl (μ - 1) V
  scalar : ∀ i N V f, D.z i N V f = num (massless P.tr) i N (k i N V) f
  odd : ∀ V, lpar V = -V → ∀ i N, k i N V = 0
  mirror : ∀ μ i N V γ, k i N (lrefl μ V) γ = sign μ γ * star (k i N V γ)
  /-- The analytic clause: the scalar is near the mean value of the field. -/
  centred : ScalarCentred D
  plus : OneMap.PlusClause X

/-- No parity or reflection covariance on any map other than the time
reflection on P.R. The full rotation condition itself is retained. -/
structure Core {P : Programme} (X : Xi.Auxiliary P) (D : BoundsSplit.Notes P.tr)
    (n : Names) (k : ℕ → ℕ → Label → List (Fin 4) →₀ ℂ) : Prop where
  data : Scalars X D k
  maps : QuarterCovariant P.R
  time : TimeFlip P.R
  name : Xi.PlusName n
  dims : Action.NameDims n
  mirror : MirrorList n
  current : QuarterCurrent n

variable {P : Programme} {X : Xi.Auxiliary P} {D : BoundsSplit.Notes P.tr}
  {n : Names} {k : ℕ → ℕ → Label → List (Fin 4) →₀ ℂ} {o : Ordered.Fields P}

theorem core_iff :
    Core X D n k ∧ OneMap.Covariant D.R ↔
    AveragedRenorm X D k ∧ ListConditions n ∧ QuarterConditions P.R n := by
  constructor
  · rintro ⟨h, d⟩
    exact ⟨⟨(covariant_iff h.maps).mpr h.time, d, h.data.atZero, h.data.generators, h.data.reflection,
        h.data.scalar, h.data.odd, h.data.mirror, h.data.centred, h.data.plus⟩,
      ⟨h.name, odd_names h.current h.mirror.toMirrorNames, h.dims, h.mirror⟩, h.maps, h.current⟩
  · rintro ⟨a, l, q⟩
    exact ⟨⟨⟨a.atZero, a.generators, a.reflection, a.scalar, a.odd, a.mirror, a.centred, a.plus⟩,
      q.maps, a.fields.refl 3, l.name, l.dims, l.mirror, q.current⟩, a.notes⟩

theorem massless_iff (m : Massless P D o) :
    Core X D n k ↔ AveragedRenorm X D k ∧ ListConditions n ∧ QuarterConditions P.R n := by
  rw [← core_iff]
  exact ⟨fun h => ⟨h, covariant_of_ren m.plain.symm ((covariant_iff h.maps).mpr h.time)⟩, And.left⟩

/-- A direct input with the two explicit columns, without additional
oddness, covariance or mirror fields in the conclusion to check. -/
theorem explicit_core (s t : ℂ) (data : Scalars X D k) (q : QuarterCovariant P.R)
    (time : TimeFlip P.R) (name : Xi.PlusName n) (hφ : n.φ ∈ Label.dim 6)
    (hR : ∀ μ, n.R μ ∈ Label.dim 6) (hδ : ∀ α j, ∀ V ∈ Label.dim j, n.δ α V ∈ Label.dim (j + 1)) :
    Core X D (names s t n) k := by
  obtain ⟨l, j⟩ := named_list s t n name hφ hR hδ
  exact ⟨data, q, time, l.name, l.dims, l.mirror, j⟩

end LatticeSymm

#print axioms LatticeSymm.covariant_iff
#print axioms LatticeSymm.core_iff
#print axioms LatticeSymm.massless_iff
#print axioms LatticeSymm.explicit_core
