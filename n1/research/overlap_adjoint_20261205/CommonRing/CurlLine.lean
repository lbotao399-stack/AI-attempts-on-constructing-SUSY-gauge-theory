import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The weight-one line of Curl §1, before selecting any pure sector. Use its measured descendant as the basis. -/
noncomputable section
namespace XuGap.NativeSchwartz
open Module

set_option maxHeartbeats 1800000

variable {V : Type} [AddCommGroup V] [Module ℂ V]

structure CurlLine (V : Type) [AddCommGroup V] [Module ℂ V] where
  bar : Fin 2 → Module.End ℂ V
  χ : V
  up : Module.End ℂ V
  down : Module.End ℂ V
  T : Submodule ℂ V
  R : V
  mult : finrank ℂ (T ⊓ LinearMap.ker up : Submodule ℂ V) = 1
  first : bar 1 χ ∈ T
  second : bar 0 (down χ) ∈ T
  current : R ∈ T
  highest : up R = 0
  top : up χ = 0
  ladder : up (down χ) - down (up χ) = (3:ℂ) • χ
  bracket : up (bar 1 χ) - bar 1 (up χ) = bar 0 χ
  plus : up (bar 0 (down χ)) = bar 0 (up (down χ))
  anti : ∀ x, bar 0 (bar 1 x) + bar 1 (bar 0 x) = 0
  square : ∀ x, bar 0 (bar 0 x) = 0

variable (A : CurlLine V)

def CurlLine.E : V := (3:ℂ) • A.bar 1 A.χ - A.bar 0 (A.down A.χ)

theorem CurlLine.raised : A.up A.E = 0 := by
  have hb := A.bracket
  have hl := A.ladder
  rw [A.top,map_zero,sub_zero] at hb hl
  rw [CurlLine.E,map_sub,map_smul,hb,A.plus,hl,map_smul,sub_self]

theorem CurlLine.image :
    A.bar 0 A.E = (-3:ℂ) • A.bar 1 (A.bar 0 A.χ) := by
  rw [CurlLine.E,map_sub,map_smul,A.square,sub_zero,
    eq_neg_of_add_eq_zero_left (A.anti _),smul_neg,neg_smul]

theorem CurlLine.primitive (live : A.bar 1 (A.bar 0 A.χ) ≠ 0) :
    ∃ z : ℂ, A.bar 0 A.R = A.bar 1 (z • A.bar 0 A.χ) := by
  have hn : A.E ≠ 0 := by
    intro e
    have h := A.image
    rw [e,map_zero] at h
    exact live ((smul_eq_zero.mp h.symm).resolve_left (by norm_num))
  let L := A.T ⊓ LinearMap.ker A.up
  let v : L := ⟨A.E,A.T.sub_mem (A.T.smul_mem _ A.first) A.second, A.raised⟩
  let w : L := ⟨A.R,A.current,A.highest⟩
  have hv : v ≠ 0 := fun h => hn (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ) v hv).mp A.mult w
  have h : c • A.E = A.R := congrArg Subtype.val hc
  refine ⟨c * (-3),?_⟩
  rw [← h,map_smul,A.image,smul_smul,map_smul]

#print axioms XuGap.NativeSchwartz.CurlLine
#print axioms XuGap.NativeSchwartz.CurlLine.E
#print axioms XuGap.NativeSchwartz.CurlLine.raised
#print axioms XuGap.NativeSchwartz.CurlLine.image
#print axioms XuGap.NativeSchwartz.CurlLine.primitive
end XuGap.NativeSchwartz
