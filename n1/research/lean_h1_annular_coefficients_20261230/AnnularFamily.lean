import XuGap.NativeOriginalB7PhysicalAnnulus947
import D4Bridge.AnnularMeasurement

/-!
# An annular reading at the same radius as the shape
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

open NativeOriginalB7PhysicalAnnulus947

variable {I V : Type} [AddCommGroup V] [Module ℂ V]

abbrev Family (s : ℕ → ℝ) := familySpace (E := AnnularShape) (fun n => (s n : ℂ))

def measurement (A₀ : SiteData I V) (s : ℕ → ℝ) (v O : V) :
    (ℕ → AnnularShape) →ₗ[ℂ] (ℕ → I → ℂ) where
  toFun g n i := annularMeasurement A₀ s O (g n) v n i
  map_add' := by intros; funext n i; simp
  map_smul' := by intros; funext n i; simp

theorem seed_read (A₀ : SiteData I V) (s : ℕ → ℝ) (v O : V) (k : ℤ) (a : AnnularShape)
    (n : ℕ) (i : I) :
    measurement A₀ s v O (familySeed (fun j => (s j : ℂ)) k a) n i =
      (s n : ℂ)^k * annularMeasurement A₀ s O a v n i := by
  simp [measurement, familySeed]

#print axioms XuGap.AnnularTransfer.Family
#print axioms XuGap.AnnularTransfer.measurement
#print axioms XuGap.AnnularTransfer.seed_read
end XuGap.AnnularTransfer
