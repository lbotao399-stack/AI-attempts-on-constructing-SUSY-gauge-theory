import ChiralAlignment.BareRank
import ChiralAlignment.Stable
import ChiralAlignment.Orders

/-! The finite matrix belongs in the transported coordinates. Both original names and the raw map stay fixed. A physical comparison is a bound on the full, un-inverted columns with the actual selected indices. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
open ChargedWave (Step Chart Along)
namespace ChiralAlignment

variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P} {n : Names}
  {c d : ℂ} {s : Selection P.R} {l : Chart} {b : ℕ → ℝ} {C : ℝ}
  {T : Theory} {F : Frame freeM T} {p m : T.dim 6}

def baseAt (X : LatticeGap.Xi.Auxiliary P) (n : Names) (c d : ℂ) (l : Chart)
    (i N : ℕ) : freeM.X 6 × freeM.X 6 :=
  let f := rawMap P.R X i N
  let u := units n c d
  total (l.step i N) N (Prod.map f f u)

theorem base_exact (k : Bare P.R X n c d) (u : c ≠ 0) (v : d ≠ 0)
    (l : Chart) (i N : ℕ) :
    baseAt X n c d l i N = total (l.step i N) N (x,y) := by
  simp only [baseAt,unit_pair k u v]

def Check (X : LatticeGap.Xi.Auxiliary P) (n : Names) (c d : ℂ) (l : Chart)
    (b : ℕ → ℝ) (C : ℝ) (F : Frame freeM T) (p m : T.dim 6)
    (δ : ℝ) (j i N : ℕ) : Prop :=
  let r := l.step i N
  let q := l.tier j
  q ≤ N ∧ ChargedWave.Drift r q (l.ratio j i N) C ∧ Allow r b q N ∧
    ∃ t : ℂ, ‖total r q (pairAt F p m j t) - baseAt X n c d l i N‖ < δ

theorem transfer (k : Bare P.R X n c d) (u : c ≠ 0) (v : d ≠ 0)
    {δ : ℝ} (e : 0 < δ) {j i N : ℕ}
    (h : Check X n c d l b C F p m (δ / Real.exp C) j i N) :
    Compare F p m l b δ j i N := by
  obtain ⟨r,g,a,t,z⟩ := h
  rw [base_exact k u v] at z
  refine ⟨r,a,x,y,t,by simpa using e,by simpa using e,?_⟩
  have f := compare_full g r (even_ne a) (pairAt F p m j t) (x,y)
  exact f.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ (Real.exp_pos C)).mp z)

/-- The scale and both columns are on the same lattice. The outer sequence of
levels is taken last. -/
def Cross (X : LatticeGap.Xi.Auxiliary P) (n : Names) (c d : ℂ) (l : Chart)
    (b : ℕ → ℝ) (C : ℝ) (s : Selection P.R) (F : Frame freeM T) (p m : T.dim 6) : Prop :=
  ∀ δ : ℝ, 0 < δ → Along (fun j i N => Check X n c d l b C F p m δ j (s.p i) (s.c N))

end ChiralAlignment

#print axioms ChiralAlignment.base_exact
#print axioms ChiralAlignment.transfer
