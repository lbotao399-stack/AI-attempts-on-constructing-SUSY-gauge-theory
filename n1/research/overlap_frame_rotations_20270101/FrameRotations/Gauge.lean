import FrameRotations.Tests
import ChiralAlignment.Coordinates

/-! The input contains maps and scales. The calibration is measured on the fixed right-hand column of ChiralAlignment. No sequence of charge factors is supplied. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

structure Coordinates (T : Theory) where
  J : ∀ N, ℕ → T.dim N ≃ₗ[ℂ] freeM.X N
  r : ℕ → ℝ
  step : ∀ N i (V : T.dim N) (W : T.dim (N+1)), (W : T.L) = V →
    J (N+1) i W = freeM.inc N (J N i V)

variable {T : Theory} {F : Frame freeM T}

def forget (F : Frame freeM T) : Coordinates T := ⟨F.J,F.r,F.step⟩

def reference (C : Coordinates T) (i : ℕ) : T.L :=
  T.δb 1 ((C.J 6 i).symm ChiralAlignment.y : T.L)

open Classical in
def reading (C : Coordinates T) (i : ℕ) : ℂ :=
  if h : reference C i ∈ T.dim 7 then
    -ChiralAlignment.pick (C.J 7 i ⟨reference C i,h⟩)
  else 0

def factor (C : Coordinates T) (i : ℕ) : ℂ :=
  if reading C i = 0 then 1 else (reading C i)⁻¹

def measured (C : Coordinates T) : Frame freeM T :=
  ⟨C.J,factor C,C.r,C.step⟩

theorem factor_ne (C : Coordinates T) (i : ℕ) : factor C i ≠ 0 := by
  unfold factor
  split
  · exact one_ne_zero
  · exact inv_ne_zero (by assumption)

theorem read_value {C : Coordinates T} {i : ℕ} {z : ℂ} (a : z ≠ 0)
    (v : T.dim 7) (h : (v : T.L) = z • reference C i) :
    -ChiralAlignment.pick (C.J 7 i v) = z * reading C i := by
  have m : reference C i ∈ T.dim 7 := by
    have p := v.property
    rw [h] at p
    exact ((T.dim 7).smul_mem_iff a).mp p
  rw [show v = z • (⟨reference C i,m⟩ : T.dim 7) from Subtype.ext h,
    map_smul,map_smul,smul_eq_mul,reading,dif_pos m,mul_neg]

end FrameRotations

#print axioms FrameRotations.factor_ne
#print axioms FrameRotations.read_value
