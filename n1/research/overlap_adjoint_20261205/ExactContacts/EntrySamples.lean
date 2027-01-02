import ExactContacts.SampleLinks

/-!
# One real determinant table for all complex separated tests
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied LatticeGap LatticeGap.Xi XuGap.MagneticGrid
open XuGap.MagneticFock947 ExactContacts.Marked
variable {n m : ℕ} [NeZero n] {β : ℝ} {D : Op n}
open MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N : ℕ} {f g : GoT.Test}

def entryTable (m : ℕ) (β : ℝ) (p q : Point n) :=
  sample m 4 (fun z => ∫ U, differenceDensity β z p q U ∂linkMeasure n)

theorem entry_table (b : Geometry) (h : slotCount b.n < m) (β : ℝ) (p q : Point b.n) :
    entryTable m β p q = ∫ U, linkEntry β p q U ∂linkMeasure b.n := by
  rw [entryTable,integral_sample (fun z => difference_integrable β z p q)]
  exact integral_congr_ae (.of_forall (sample_entry b h β p q))

def readout (X : Xi.Auxiliary P) (N : ℕ) (f g : GoT.Test)
    (F : Point (X.size N) → Point (X.size N) → ℝ) : ℂ :=
  ∑ y : Site (2*X.size N), ∑ z : Site (2*X.size N), ∑ c : Fin 3, ∑ e : Fin 3,
    f (X.pos N y) * g (X.pos N z) * (F (Magnetic.fold y,c) (Magnetic.fold z,e) : ℂ)

theorem term_eq (s : SepP X.d [f,g]) (i N : ℕ) (U : Config (X.size N))
    (y z : Site (2*X.size N)) (c e : Fin 3) :
    (Magnetic.gaugeDensity (P.tr.β i N) U : ℂ) *
      contribution X N f g (Magnetic.overlap U) y z c e =
      f (X.pos N y) * g (X.pos N z) *
        (linkEntry (P.tr.β i N) (Magnetic.fold y,c) (Magnetic.fold z,e) U : ℂ) := by
  unfold Marked.contribution linkEntry
  rw [←gauge_eq]
  by_cases h : twistedGauge (P.tr.β i N) U = 0
  · simp [h]
  by_cases a : f (X.pos N y) = 0
  · simp [a]
  by_cases b : g (X.pos N z) = 0
  · simp [b]
  have v : Magnetic.gaugeDensity (P.tr.β i N) U ≠ 0 := (gauge_eq (P.tr.β i N) U) ▸ h
  rw [spectral_pair (X.lattice N) v (fun q => supports X s a b (congrArg Prod.fst q)),
    native_entry (X.lattice N) h,Complex.ofReal_mul]
  ring

theorem density_table (s : SepP X.d [f,g]) (i N : ℕ) (U : Config (X.size N)) :
    density X i N f g U = readout X N f g (fun p q => linkEntry (P.tr.β i N) p q U) := by
  rw [Marked.density,Marked.expand]
  simp only [Finset.mul_sum,term_eq s,readout]

end ExactContacts.Sampling
