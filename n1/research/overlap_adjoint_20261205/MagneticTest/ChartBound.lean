import ChartIntegral

/-!
# Original local readings are bounded by the same quotient
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable {A : Boxes S} {d : ℝ} {l : ℕ → ℕ} (L : OrderedBoxes v w d A l)

open Real
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} (c : Cover ρ)
theorem piece_le (b : Micro S) (K : ℕ) {u t : MagCoord} (hu : u ∈ c.centers) (ht : t ∈ c.centers) :
    localRatio b (c.localProbe K 0 u) (c.localProbe K π t) ≤ b.quotient K := by
  rw [ratio_decomposition b c K]
  apply le_trans (single_le_sum (f := fun t => localRatio b (c.localProbe K 0 u)
    (c.localProbe K π t)) (fun _ hy => ratio_sign b c K hu hy) ht)
  exact single_le_sum (f := fun u => ∑ t ∈ c.centers, localRatio b (c.localProbe K 0 u)
    (c.localProbe K π t)) (fun _ hx => sum_nonneg fun _ hy => ratio_sign b c K hx hy) hu

def Cover.pieces (c : Cover ρ) (A : Boxes S) (l : ℕ → ℕ) (K : ℕ)
    (t : c.centers × c.centers) (i j : ℕ) : ℂ :=
  ↑(localRatio (A.fixed (l i) j) (c.localProbe K 0 t.1.val) (c.localProbe K π t.2.val))

theorem chart_sum (f : MagCoord → MagCoord → ℂ) :
    (∑ t : c.centers × c.centers, f t.1.val t.2.val) =
      ∑ x ∈ c.centers, ∑ y ∈ c.centers, f x y := by
  rw [Fintype.sum_prod_type]
  apply Eq.trans _ (Finset.sum_attach c.centers (fun x => ∑ y ∈ c.centers, f x y))
  exact sum_congr rfl fun x _ => Finset.sum_attach c.centers (f x.val)

theorem pieces_sum (A : Boxes S) (l : ℕ → ℕ) (K i j : ℕ) :
    (∑ t, c.pieces A l K t i j) = ((A.fixed (l i) j).quotient K : ℂ) := by
  rw [ratio_decomposition _ c K]
  simp only [Complex.ofReal_sum]
  exact chart_sum c (fun x y => ↑(localRatio (A.fixed (l i) j)
    (c.localProbe K 0 x) (c.localProbe K π y)))

include L in
theorem pieces_interval (t : c.centers × c.centers) (i : ℕ) :
    ∀ᶠ j in atTop, ‖c.pieces A l (3^p.j) t i j‖ ≤ quotientCeiling S d := by
  filter_upwards [L.base.holds i] with j h
  rw [Cover.pieces,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (ratio_sign _ _ _ t.1.property t.2.property)]
  exact (piece_le c _ _ t.1.property t.2.property).trans (quotient_interval h).2

include L in
theorem pieces_bound : FamilyBound (c.pieces A l (3^p.j)) :=
  ⟨fun t i => ⟨_,pieces_interval L c t i⟩,fun t => ⟨_,Eventually.of_forall (pieces_interval L c t)⟩⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.piece_le
#print axioms XuGap.MagneticGrid.chart_sum
#print axioms XuGap.MagneticGrid.pieces_sum
#print axioms XuGap.MagneticGrid.pieces_interval
#print axioms XuGap.MagneticGrid.pieces_bound
