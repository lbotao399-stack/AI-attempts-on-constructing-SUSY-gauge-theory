import AnnularFamily
import AnnularClosure

/-!
# The original Laurent span is controlled exactly when every seed is controlled
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

open NativeOriginalB7PhysicalAnnulus947
variable {I V : Type} [AddCommGroup V] [Module ℂ V]

def SeedBound (P₀ : Separated I V) (A₀ : SiteData I V) (s : ℕ → ℝ) : Prop :=
  ∀ (k : ℤ) (h : AnnularShape) (v O : V), Coefficients P₀ s
    (fun n i => (s n : ℂ)^k * annularMeasurement A₀ s O h v n i)

def FamilyBound (P₀ : Separated I V) (A₀ : SiteData I V) (s : ℕ → ℝ) : Prop :=
  ∀ (h : Family s) (v O : V), Coefficients P₀ s (measurement A₀ s v O h.val)

def fitted (P₀ : Separated I V) (s : ℕ → ℝ) : Submodule ℂ (ℕ → I → ℂ) where
  carrier := {x | Fits P₀ s x}
  zero_mem' := fits_zero _ _
  add_mem' := fits_add
  smul_mem' c _ a := fits_bounded a (fun _ => c) ‖c‖ (norm_nonneg c)
    (Eventually.of_forall fun _ => le_rfl)

theorem seed_iff (P₀ : Separated I V) (A₀ : SiteData I V) (s : ℕ → ℝ) :
    SeedBound P₀ A₀ s ↔ FamilyBound P₀ A₀ s := by
  let r : ℕ → ℂ := fun n => s n
  have eq (k : ℤ) (h : AnnularShape) (v O : V) :
      measurement A₀ s v O (familySeed r k h) =
      fun n i => (s n : ℂ)^k * annularMeasurement A₀ s O h v n i :=
    funext fun n => funext fun i => seed_read A₀ s v O k h n i
  constructor
  · intro h z v O
    have incl : Family s ≤ (fitted P₀ s).comap (measurement A₀ s v O) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨k, a⟩, rfl⟩
      change Fits P₀ s (measurement A₀ s v O (familySeed r k a))
      rw [eq]
      exact from_coefficients (h k a v O)
    exact to_coefficients (incl z.property)
  · intro h k a v O
    rw [← eq]
    exact h ⟨familySeed r k a, familySeed_mem r k a⟩ v O

#print axioms XuGap.AnnularTransfer.SeedBound
#print axioms XuGap.AnnularTransfer.FamilyBound
#print axioms XuGap.AnnularTransfer.fitted
#print axioms XuGap.AnnularTransfer.seed_iff
end XuGap.AnnularTransfer
