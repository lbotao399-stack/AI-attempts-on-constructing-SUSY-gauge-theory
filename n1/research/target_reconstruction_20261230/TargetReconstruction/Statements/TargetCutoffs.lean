import TargetReconstruction.Statements.Cutoff

/-!
# Finite cutoffs on the lattice of `Paper.Target`: statements (Steps 14, 15, 17)

`CutoffLaws` is a list of finite identities. Here they are asked for the lattice of the target itself: the expectation value of `Paper.Target`, the period `d`, the spacing `d / N`, and local fields at the sites.
**Nothing is proved here**, except for the composition with `FirstFromCutoff`.

**Local fields** (`SiteFields`). A label `v` of any space `V` gives at each site a bounded measurable function of the links with values in the Grassmann algebra. Two laws are asked: the parity of labels is the parity of the Grassmann
algebra, and one lattice step maps the field at a site to the field at the next site, with the sign of the seam. Renormalization and scalar parts are contained in the map `φ`, which may depend on the cutoff; a scalar part that is
the same at all sites respects both laws. `TargetSiteFields` says that the fields of the target with a matrix `Z` are such fields.

**Smeared fields.** The test function is summed over its translates by periods, with a sign for each seam that a fermionic label crosses. So no support condition is needed, and all translations of the grid are exact.

* `TargetCutoffs`: these fields give data `Cutoffs` with exactly these values, and `CutoffLaws` holds as soon as the values converge.
* `BoxWords`: for test functions with supports inside the box, the values for the target labels are `Paper.latticeCorrelation` of the product test function. So the limit in `CutoffLaws` and the limit in `Paper.SuperYangMills` are
  limits of the same numbers. The step from products to all time-ordered test functions needs the bounds of `LatticeLimit`; it is not a part of this file.

**What is used from others.** Translations by one step: `expectation_translate`, `signedSubst_field` (Renko6626, `overlap_actual_source_20261231/translation`). Integrability and the denominator: `Paper.step03` (#1639). The
periodized source of target labels and `BoxWords` for it: `periodizedProductSource`, `actual_noWrap_source` (`native_referee_source_packet111_20261230`).

**Not here.** The limit; right angles (the field strength is one forward plaquette, so a right angle or a reflection maps it to another plaquette); positivity; the bound for many fields.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## One lattice step -/

/-- The gluino changes sign on the links in the direction `μ` that leave these sites (`Paper.latticeIntegral`). -/
def AtSeam {N : ℕ+} (μ : Fin 4) (x : Lattice N) : Prop := x μ = ((N.val/2 : ℕ) : ZMod N.val)

open Classical in
/-- The step of the gluino: the component at `x` goes to the component at `x + e_μ`, with the sign of the seam. -/
def stepGluino {N : ℕ+} (μ : Fin 4) : Grassmann N →ₐ[ℂ] Grassmann N :=
  ExteriorAlgebra.map (LinearMap.pi fun p : Component N => (if AtSeam μ (p.1 - unitStep μ) then (-1:ℂ) else 1) • LinearMap.proj (p.1 - unitStep μ, p.2))

/-- The step of the links. A step of the gluino lattice is two steps of the lattice of the links. -/
def stepLinks {N : ℕ+} (μ : Fin 4) (U : GaugeField (N*2)) : GaugeField (N*2) := fun e => U (e.1 + unitStep μ + unitStep μ, e.2)

/-- The parity of the Grassmann algebra: every generator changes its sign. -/
def gluinoParity {N : ℕ+} : Grassmann N →ₐ[ℂ] Grassmann N := ExteriorAlgebra.map (-LinearMap.id)

/-! ## Local fields -/

open Classical in
/-- **Local fields with labels in `V`** on the lattice of the target with `N` sites in each direction. -/
structure SiteFields (o : Ops V) (N : ℕ+) where
  φ : V →ₗ[ℂ] (Lattice N → GaugeField (N*2) → Grassmann N)
  /-- Bounded and measurable in the links. The overlap operator is not continuous, so continuity is not asked. -/
  tame : ∀ v x (r : Grassmann N →ₗ[ℂ] ℂ), Measurable (fun U => r (φ v x U)) ∧ ∃ C, ∀ U, ‖r (φ v x U)‖ ≤ C
  parity : ∀ v x U, φ (o.par v) x U = gluinoParity (φ v x U)
  /-- Covariance under one step. A fermionic field gets a sign at the seam. -/
  step : ∀ μ v x U, stepGluino μ (φ v x (stepLinks μ U)) = φ (if AtSeam μ x then o.par v else v) (x + unitStep μ) U

/-- The sum over the translates by `d m`, where `m` runs over the integer vectors with even or with odd sum. -/
def wrapped (d : ℝ) (even : Bool) (f : Test) (y : Space) : ℂ :=
  ∑' m : Fin 4 → ℤ, if decide (Even (∑ μ, m μ)) = even then f (y + d • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)) else 0

/-- **The smeared field**: a sum over the sites, with spacing `d / N`. An odd number of seams turns `v` into `o.par v`. -/
def SiteFields.smeared {o : Ops V} {N : ℕ+} (F : SiteFields o N) (d : ℝ) (v : V) (f : Test) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ x : Lattice N, ((d / N : ℝ) : ℂ)^4 •
    (wrapped d true f (position (d / N) x) • F.φ v x U + wrapped d false f (position (d / N) x) • F.φ (o.par v) x U)

/-- The value of a word: the expectation value of `Paper.Target` of the ordered product. -/
def SiteFields.value {o : Ops V} {N : ℕ+} (F : SiteFields o N) (d β : ℝ) (c : SU2 → ℝ) (w : Word V) : ℂ :=
  expectation β c fun U => (w.map fun e => F.smeared d e.1 e.2 U).prod

/-- With labels in `V`, the fields of the target are the lattice fields of `Paper.Target` with the renormalization matrix `Z`. -/
def SiteFields.IsTarget {o : Ops V} {N : ℕ+} (F : SiteFields o N) (j : (Field → ℂ) →ₗ[ℂ] V) (Z : Matrix Field Field ℂ) : Prop :=
  ∀ l x U, F.φ (j (Pi.single l 1)) x U = ∑ m, Z l m • latticeField x U m

/-! ## The statements -/

/-- **The finite identities on the lattice of the target.** The limit is the only hypothesis beside the choices. -/
def TargetCutoffs : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)),
    0 < d → IsCutoff c → Tendsto (fun n => (N n : ℝ)) atTop atTop →
    ∃ K : Cutoffs V, (∀ n, K.a n = d / N n) ∧ (∀ n w, K.value n w = (F n).value d (β n) c w) ∧
      ∀ S : Word V → ℂ, (∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) → CutoffLaws o d K S

/-- **The fields of the target are local fields**, for each matrix `Z` that does not mix bosonic and fermionic fields. -/
def TargetSiteFields : Prop :=
  ∀ (o : Ops (Field → ℂ)), ForTarget o → ∀ (N : ℕ+) (Z : Matrix Field Field ℂ), (∀ l m, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0) →
    ∃ F : SiteFields o N, F.IsTarget LinearMap.id Z

/-- **The same numbers as in `Paper.Target`**, if all supports are inside the box. -/
def BoxWords : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d β : ℝ) (c : SU2 → ℝ) (N : ℕ+) (F : SiteFields o N) (Z : Matrix Field Field ℂ),
    0 < d → IsCutoff c → F.IsTarget j Z → ∀ {k : ℕ} (l : Fin k → Field) (f : Fin k → Test), (∀ i, ∀ x ∈ tsupport (f i), ∀ μ, |x μ| < d / 2) →
      F.value d β c (List.ofFn fun i => (j (Pi.single (l i) 1), f i)) = latticeCorrelation (N:=N) (d / N) β c Z l fun y => ∏ i, f i (y i)

/-! ## The composition -/

/-- Seven clauses of `PeriodicLaws` for the limits of the correlations on the lattice of the target. -/
theorem firstLaws_of_target (h : TargetCutoffs) (g : FirstFromCutoff) (o : Ops V) {d : ℝ} {c : SU2 → ℝ} {β : ℕ → ℝ} {N : ℕ → ℕ+} (F : ∀ n, SiteFields o (N n))
    (hd : 0 < d) (hc : IsCutoff c) (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop) {S : Word V → ℂ}
    (hS : ∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w))) : FirstLaws o d S := by
  obtain ⟨K, -, -, hK⟩ := h V o d c β N F hd hc hN
  exact g V o d K S (hK S hS)

end
end TargetReconstruction
