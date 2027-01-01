import ExactContacts.Quotient

/-!
# A nonnegative atomic kernel on pairs of sites

By definition the kernel is zero on the folded diagonal. No
separated pair samples the omitted entries. Off the diagonal it
is the original Haar integral of all nine coloured coefficients.
-/

noncomputable section
open scoped ComplexOrder
open MeasureTheory LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure.Occupied
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

def edgeWord (x y : Site n) : Bra (Slot n) :=
  if x = y then 0 else ∑ c, ∑ e, mark (x,c) * mark (y,e)

def edgeDensity (β : ℝ) (x y : Site n) (U : Config n) : ℂ :=
  (Magnetic.gaugeDensity β U : ℂ) * gaussian (charge * Magnetic.overlap U) (edgeWord x y)

def edge (β : ℝ) (x y : Site n) : ℝ :=
  ∫ U, (edgeDensity β x y U).re ∂linkMeasure n

theorem edge_continuous (β : ℝ) (x y : Site n) : Continuous (edgeDensity β x y) := by
  have e (U : Config n) :
      edgeDensity β x y U = (Magnetic.gaugeDensity β U : ℂ) *
        gaussian (LatticeDag.Periodic.extension U 0) (edgeWord x y) := by
    by_cases h : Magnetic.gaugeDensity β U = 0
    · simp [edgeDensity,h]
    rw [LatticeDag.Periodic.extension_eq h,majorana_zero]; rfl
  rw [funext e]
  exact (Complex.continuous_ofReal.comp (LatticeDag.Periodic.gaugeDensity_continuous _)).mul
    ((continuous_gaussian _).comp (LatticeDag.Periodic.extension_continuous 0))

theorem edge_zero (β : ℝ) (x : Site n) : edge β x x = 0 := by
  simp [edge,edgeDensity,edgeWord]

variable (b : Geometry) (β : ℝ) (x y : Site b.n)

theorem edge_density_nonneg (U : Config b.n) :
    0 ≤ edgeDensity β x y U := by
  by_cases h : Magnetic.gaugeDensity β U = 0
  · simp [edgeDensity,h]
  apply mul_nonneg (Complex.nonneg_iff.mpr ⟨Recon.Flux.density_nonneg _ _,rfl⟩)
  rw [edgeWord]
  split
  · simp
  next d =>
    simp only [map_sum]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      magnetic_nonneg b h (fun a => d (congrArg Prod.fst a))

theorem edge_nonneg : 0 ≤ edge β x y :=
  integral_nonneg fun U => (Complex.nonneg_iff.mp (edge_density_nonneg b β x y U)).1

theorem edge_eq :
    (∫ U, edgeDensity β x y U ∂linkMeasure b.n) = (edge β x y : ℂ) := by
  refine (integral_congr_ae (.of_forall fun U => ?_)).trans (integral_ofReal (𝕜 := ℂ))
  exact Complex.ext rfl (Complex.nonneg_iff.mp (edge_density_nonneg b β x y U)).2.symm

variable {P : Programme} {X : Auxiliary P} (i N : ℕ) {f g : GoT.Test}

theorem edgeExpansion (s : SepP X.d [f,g]) (U : Config (X.size N)) :
    density X i N f g U =
      ∑ y, ∑ z, f (X.pos N y) * g (X.pos N z) *
        edgeDensity (P.tr.β i N) (Magnetic.fold y) (Magnetic.fold z) U := by
  rw [density,expand]
  simp only [Finset.mul_sum,contribution]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases a : f (X.pos N y) = 0
  · simp [a]
  by_cases b : g (X.pos N z) = 0
  · simp [b]
  simp only [edgeDensity,edgeWord,if_neg (supports X s a b),map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end ExactContacts.Marked
