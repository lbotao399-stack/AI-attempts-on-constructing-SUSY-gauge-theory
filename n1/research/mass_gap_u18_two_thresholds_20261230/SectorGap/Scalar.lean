import SectorGap.Selected
import SectorGap.Signs
import LatticeDag.XiSymmetry

/-!
# A signed order parameter on the same selected lattice

Use the lattice one-point function, not a chiral symmetry hypothesis on
a sector. The one common label is a preimage in dimension at most three.
The theorem leaves open its identification with any chosen bare insertion.
-/

noncomputable section

open scoped InnerProductSpace Topology
open MeasureTheory Filter Set GoT GoT.Theory LatticeGap

namespace SectorGap

def Value (T : Theory) (z : ℂ) : Prop :=
  ∀ h : Test, ⟪(T.Ω : T.H), (T.field T.φ h T.Ω : T.H)⟫_ℂ = z * ∫ x, h x

theorem one_test {h : Test} (hc : HasCompactSupport h) : TimeOrdered ![h] := by
  refine ⟨fun i => ?_, fun i j lt => by omega⟩
  fin_cases i
  exact hc

theorem one_integral (z : ℂ) (h : Fin 1 → Test) :
    (∫ x : Fin 1 → E4, z * ∏ j, h j (x j)) = z * ∫ x, h 0 x := by
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (ι := Fin 1) (𝕜 := ℂ) (E := fun _ => E4) (fun j x => h j x)]
  simp

/-- Tube uniqueness at order one identifies the real-time value with
the ordered Euclidean one-point integral in the lattice limit. -/
theorem one_value {T : Theory} {B : Fin 1 → T.L} {F : (Fin 1 → Fin 4 → ℂ) → ℂ}
    (c : Continues T B F) (e : B 0 = T.φ)
    {z : ℂ} (val : Value T z) {f : Test} (hc : HasCompactSupport f) (hf : (∫ x, f x) = 1) :
    (∫ x : Fin 1 → E4, F (euclid x) * ∏ j, (![f] : Fin 1 → Test) j (x j)) = z := by
  have a : Continues T B (fun _ => z) := by
    refine ⟨differentiableOn_const _, fun g _ => ?_⟩
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      e, val (g 0), one_integral]
    exact tendsto_const_nhds
  rw [corr_unique c a (one_test hc), one_integral]
  simp only [Matrix.cons_val_zero, hf, mul_one]

theorem scalar_corr {v : Vacua} {l : v.Λ} {V : Label} (e : v.read l V = (v.T l).φ)
    {z : ℂ} (val : Value (v.T l) z)
    (c : ∀ k W, Continues (v.T l) (fun j => v.read l (W j)) (v.W l k W))
    {f : Test} (hc : HasCompactSupport f) (hf : (∫ x, f x) = 1) :
    v.corr l ![V] ![f] = z := by
  exact one_value (c 1 ![V]) e val hc hf

/-- Centering at finite cutoff survives the actual nested limits. -/
theorem one_point_zero (P : Programme) (s : Selection P.R) (V : Label) (f : Test)
    {B : ℕ → ℂ} {z : ℂ}
    (a : ∀ᶠ i in atTop, Tendsto
      (fun N => (P.R.sub s.p s.c s.hp s.hc).corr i N ![V] ![f]) atTop (𝓝 (B i)))
    (b : Tendsto B atTop (𝓝 z)) : z = 0 := by
  have zero (i N) : (P.R.sub s.p s.c s.hp s.hc).corr i N ![V] ![f] = 0 := by
    change P.R.corr (s.p i) (s.c N) ![V] ![f] = 0
    rw [← LatticeDag.Xi.corrA_ofFn]
    simpa only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero] using
      LatticeDag.Xi.corrA_single (P := P) (s.p i) (s.c N) V f
  refine tendsto_nhds_unique b (tendsto_const_nhds.congr' ?_)
  filter_upwards [a] with i hi
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun N => (zero i N).symm) hi

/-- The empty normalization has already been divided exactly once by
the finite regulator. The centered one-point function is zero on every
lattice, so both iterated limits are zero. -/
theorem scalar_average (P : Programme) (s : Selection P.R) {v : Vacua}
    (lim : IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v) (V : Label)
    {f : Test} (hc : HasCompactSupport f) :
    Integrable (fun a => v.corr a ![V] ![f]) v.μ ∧
    (∫ a, v.corr a ![V] ![f] ∂v.μ) = 0 := by
  obtain ⟨B, hb⟩ := lim.converges
  obtain ⟨hc', hi, hv⟩ := hb 1 ![V] ![f] (one_test hc)
  exact ⟨hi, one_point_zero P s V f (B := fun i => B i 1 ![V] ![f]) hc' hv⟩

/-- The same map of labels, value and full-measure set for the lattice
observables, the condensate, the optional property and the physical gap. -/
def Signed (v : Vacua) (p : Theory → Prop) (ξ : ℂ) : Prop :=
  ∃ V ∈ Label.dim 6, ∃ (z : v.Λ → ℂ) (σ : Label → Label) (A : Set v.Λ),
    MeasurableSet A ∧ (∀ᵐ l ∂v.μ, l ∈ A) ∧ (∀ W, OnSet v A W) ∧
    (∀ l ∈ A, InSector v σ l ∧ SYM (v.T l) ∧ p (v.T l) ∧
      v.read l V = (v.T l).φ ∧ Value (v.T l) (z l) ∧ z l ^ 2 = ξ) ∧
    ∃ a ∈ A, ∃ b ∈ A, z a ≠ 0 ∧ z b = -z a ∧ z a ≠ z b ∧
      ∀ f : ℂ → ℂ, Integrable (fun x => f (z x)) v.μ ∧
        (∫ x, f (z x) ∂v.μ) = (f (z a) + f (z b)) / 2

/-- Inputs p are read in the very sector whose gap and further outputs
q are required. The two applications use distinct continuum proofs. -/
def Supply (p q : Theory → Prop) : Prop :=
  ∀ T, SYM T → p T → MassGap T ∧ q T

/-- The actual raw scalar tested in the average is the one used to select
vacua of both signs. -/
theorem signed_of_square {p q : Theory → Prop} (gap : Supply p q) (P : Programme) (s : Selection P.R) {v : Vacua}
    (lim : IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v)
    {ξ : ℂ} (nz : ξ ≠ 0) {V : Label} (dim : V ∈ Label.dim 6)
    (laws : ∀ᵐ l ∂v.μ, (SYM (v.T l) ∧ NoNumber (v.T l)) ∧ p (v.T l) ∧
      v.read l V = (v.T l).φ ∧ ∃ u, Value (v.T l) u ∧ u ^ 2 = ξ) : Signed v q ξ := by
  obtain ⟨f, hf⟩ := exists_shrinks 0
  have hc := LatticeGap.Zero.shr_supp hf 0
  let z (l : v.Λ) := v.corr l ![V] ![f 0]
  have hz : ∀ᵐ l ∂v.μ, Good (v.T l) ∧ SYM (v.T l) ∧ q (v.T l) ∧
      v.read l V = (v.T l).φ ∧ Value (v.T l) (z l) ∧ z l ^ 2 = ξ := by
    filter_upwards [laws, lim.continues] with l ⟨⟨sym, no⟩, pl, e, u, val, sq⟩ c
    have eq : z l = u := scalar_corr e val c hc (hf 0).2.1
    rw [eq]
    obtain ⟨g,r⟩ := gap _ sym pl
    exact ⟨⟨LatticeGap.SYM.wightman sym, no, sym.a_pos, { sym with }, g⟩,
      sym, r, e, val, sq⟩
  obtain ⟨σ, A, m, full, -, b, sec⟩ := retain lim hz
  obtain ⟨i, avg⟩ := scalar_average P s lim V hc
  haveI := v.prob
  exact ⟨V, dim, z, σ, A, m, full, b, sec,
    opposite i avg nz full fun l hl => (sec l hl).2.2.2.2.2⟩

end SectorGap

#print axioms SectorGap.scalar_average
#print axioms SectorGap.signed_of_square
