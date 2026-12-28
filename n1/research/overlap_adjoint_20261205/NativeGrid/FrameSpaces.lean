import PairedMap
import NativePair

/-!
# Paired source and image spaces of the actual compression
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n : ℕ} [NeZero n] {U : Config n} {B : ℝ}

omit [NeZero n] in
theorem fields_basis (S : Submodule ℂ (Fields n))
    (h : ∀ u ∈ S, gridJ physicalJ u ∈ S) :
    ∃ m, finrank ℂ S = m*2 ∧ Nonempty (PairBasis (gridJ physicalJ) S m) := by
  have e (u : Fields n) : gridJ physicalJ (-u) = -gridJ physicalJ u := by
    have t := field_sub 0 u
    rw [zero_sub,pair_zero,zero_sub] at t
    exact t
  exact basis_exists _ field_square e field_anti S h

variable (d : Band U B)

def outputSpace (d : Band U B) :=
  LinearMap.range (plusRead (physicalPlus n) (occupied d.F))

theorem occupied_frame_size : finrank ℂ (occupied d.H) = finrank ℂ (occupied d.F) := by
  let Z := (onFields (d.H+d.C₀)).comp (occupied d.H).subtype
  have iden (x : occupied d.H) : onFields d.H (Z x) = (x : Fields n) := by
    change onFields d.H (onFields (d.H+d.C₀) (x:Fields n)) = _
    rw [onFields_mul,mul_add,d.hh,d.hc,add_zero]
    obtain ⟨v,e⟩ := x.property
    rw [←e,onFields_mul,d.hh]
  have inj : Function.Injective Z := by
    intro x y e
    exact Subtype.ext ((iden x).symm.trans ((congrArg (onFields d.H) e).trans (iden y)))
  have r : LinearMap.range Z = occupied d.F := by
    rw [(band_graph d).2.1]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      refine ⟨⟨onFields d.H x,LinearMap.mem_range_self _ _⟩,?_⟩
      change onFields (d.H+d.C₀) (onFields d.H x) = _
      rw [onFields_mul,add_mul,d.hh,d.ch]
  have z := Z.finrank_range_add_finrank_ker
  rw [r,LinearMap.ker_eq_bot.mpr inj,finrank_bot,add_zero] at z
  exact z.symm

theorem outputs_stable (u : Fields n) (p : u ∈ outputSpace d) :
    gridJ physicalJ u ∈ outputSpace d := by
  obtain ⟨proj,ran,_,_⟩ := band_graph d
  have e := graph_reality d.F _ proj ran d.transport
  have h := zero_pair d.F proj e
  rw [outputSpace,read_range] at p ⊢
  exact ⟨paired_orthogonal _ h _ p.1,pair_plus _ p.2⟩

theorem outputs_size (a : Function.Injective (plusRead (physicalPlus n) (occupied d.F))) :
    finrank ℂ (outputSpace d) = finrank ℂ (occupied d.H) := by
  rw [occupied_frame_size d]
  have h := (plusRead (physicalPlus n) (occupied d.F)).finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr a,finrank_bot,add_zero] at h
  exact h

def relativeReading (d : Band U B) :=
  (plusProjection n).comp (onFields (d.H+d.C₀))

theorem relative_mem (u : Fields n) : relativeReading d u ∈ outputSpace d := by
  have h : onFields (d.H+d.C₀) u ∈ occupied d.F := by
    rw [(band_graph d).2.1]
    exact LinearMap.mem_range_self _ _
  exact ⟨⟨_,h⟩,rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.fields_basis
#print axioms XuGap.MagneticGrid.occupied_frame_size
#print axioms XuGap.MagneticGrid.outputs_stable
#print axioms XuGap.MagneticGrid.outputs_size
#print axioms XuGap.MagneticGrid.relative_mem
