import SelectedSector.Moment
import SelectedSector.ProbeRelations

/-! It suffices to test the vanishing relations at arbitrarily high
inverse powers. The field truncation may depend on the order and
the fixed annular profile. The factor from physical volume is retained. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz NativeOriginalB7PhysicalAnnulus947
open scoped Classical SchwartzMap FourierTransform
set_option synthInstance.maxHeartbeats 250000

variable {I V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ → ℝ}
    {p : Separated I V} {x : ℕ → I → ℂ}

def AllOrders (p : Separated I V) (r : ℕ → ℝ) (x : ℕ → I → ℂ) : Prop :=
  ∀ j : ℕ, ∃ k ≥ j, ProbeRelations p (fun n i => (r n : ℂ) ^ (-(k : ℤ)) * x n i)

theorem AllOrders.laurent (h : AllOrders p r x) (pos : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) (j : ℤ) :
    ProbeRelations p (fun n i => (r n : ℂ) ^ j * x n i) := by
  obtain ⟨k,hk,he⟩ := h (-j).toNat
  have hd : 0 ≤ j + k := by omega
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).pow (j + k : ℤ).toNat
  have ha := he.scale hc
  convert ha using 1
  funext n i
  have nz : (r n : ℂ) ≠ 0 := by exact_mod_cast (pos n).ne'
  change _ = (r n : ℂ) ^ (j + k : ℤ).toNat * (_ * _)
  rw [←zpow_natCast,Int.toNat_of_nonneg hd,←mul_assoc,←zpow_add₀ nz,add_neg_cancel_right]

local instance orderShapeAdd : AddCommGroup AnnularShape :=
  Submodule.addCommGroup (R:=ℂ) (M:=SmoothFour) fixedAnnulus
local instance orderShapeMod : Module ℂ AnnularShape :=
  Submodule.module (R:=ℂ) (M:=SmoothFour) fixedAnnulus

def ShellOrders (A : SiteData I V) (p : Separated I V) (r : ℕ → ℝ) : Prop :=
  ∀ h : AnnularShape, ∀ v y : V,
    AllOrders p r (fun n i => annularMeasurement A r y h v n i)

variable {A : SiteData I V}

theorem ShellOrders.fit (a : ShellOrders A p r) (pos : ∀ n,0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) (k : ℤ) (h : AnnularShape) (v y : V) :
    ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E) (Y : ℕ → E),
      ∀ i, Tendsto (fun n => nativePhysicalRead A r n
        (familyCutoffJet (fun n => (r n : ℂ)) k h) v y i - p.eval i (Y n)) atTop (𝓝 0) := by
  have e : (fun n i => nativePhysicalRead A r n
        (familyCutoffJet (fun n => (r n : ℂ)) k h) v y i) =
      (fun n i => (r n : ℂ) ^ k * annularMeasurement A r y h v n i) := by
    funext n i
    simp only [nativePhysicalRead_apply,familyCutoffJet,familySeed,map_smul,
      LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  have u := (a h v y).laurent pos hr k
  rw [←e] at u
  exact relation_iff.mp u

#print axioms XuGap.SelectedSector.AllOrders
#print axioms XuGap.SelectedSector.AllOrders.laurent
#print axioms XuGap.SelectedSector.ShellOrders
#print axioms XuGap.SelectedSector.ShellOrders.fit
end XuGap.SelectedSector
