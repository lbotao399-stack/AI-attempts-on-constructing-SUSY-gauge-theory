import JetIntegral

/-!
# Both original integrals and their quotient in the same physical units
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

def available (v : Chosen p S C a r J R e) (w : VacuumTime S C a r W) (d : ℝ) (b : Micro S) :=
  ∃ z : Chain b.side S.n, Nonempty (Held v w b z) ∧ Nonempty (JointTags z (3^p.j) d)

def quotientCeiling (S : MagneticScales) (d : ℝ) := S.upper * Real.exp d / vacuumPriceFloor S

variable {d : ℝ}

theorem compensated_margins (h : available v w d b) :
    0 < b.vac.integral ∧ 0 < (b.pair (3^p.j)).integral ∧
    b.vac.compensated ∈ Set.Icc (vacuumPriceFloor S) S.upper ∧
    (b.pair (3^p.j)).compensated ∈ Set.Icc (pairPriceFloor v) (S.upper*Real.exp d) := by
  obtain ⟨_,⟨a⟩,⟨t⟩⟩ := h
  exact ⟨(raw_positive a).1,(raw_positive a).2,
    ⟨held_vacuum a,vacuum_ceiling t.empty⟩,⟨held_pair a,pair_ceiling t⟩⟩

theorem quotient_interval (h : available v w d b) :
    b.quotient (3^p.j) ∈ Set.Icc (quotientBound S) (quotientCeiling S d) := by
  obtain ⟨_,_,⟨e,_⟩,_,b₁⟩ := compensated_margins h
  obtain ⟨_,⟨a⟩,⟨t⟩⟩ := h
  refine ⟨(original_margin a t.empty).2,?_⟩
  rw [←micro_quotient]
  exact (div_le_div_of_nonneg_right b₁ ((vacuum_price_positive S).le.trans e)).trans
    (div_le_div_of_nonneg_left (mul_nonneg S.hu.le (Real.exp_pos _).le)
      (vacuum_price_positive S) e)

theorem pair_coefficient_bounded (h : available v w d b) :
    0 < quotientBound S / profiles S (3^p.j) ∧
    quotientBound S / profiles S (3^p.j) ≤ b.quotient (3^p.j) / profiles S (3^p.j) ∧
    b.quotient (3^p.j) / profiles S (3^p.j) ≤ quotientCeiling S d / profiles S (3^p.j) := by
  have u := profiles_positive S (frequency_positive v.terminal)
  obtain ⟨l,r⟩ := quotient_interval h
  exact ⟨div_pos (price_positive S) u,div_le_div_of_nonneg_right l u.le,
    div_le_div_of_nonneg_right r u.le⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.compensated_margins
#print axioms XuGap.MagneticGrid.quotient_interval
#print axioms XuGap.MagneticGrid.pair_coefficient_bounded
