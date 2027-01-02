import Su2Exchange.GaugeLaw

/-! Moving a fundamental link past one transverse tree edge costs exactly one plaquette and the exposed edge. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}

def faceSize (U : Config n) (x : Site n) (μ ν : Fin 4) :=
  ‖(1:Mat2) - plaquette U x μ ν‖

theorem swap_face (U : Config n) (x : Site n) (μ ν : Fin 4) :
    faceSize U x μ ν = faceSize U x ν μ := by
  have h : star (plaquette U x μ ν) = plaquette U x ν μ := by
    simp only [plaquette,star_mul,star_star,Matrix.mul_assoc]
  unfold faceSize
  rw [← h,← star_one (R:=Mat2),← star_sub,norm_star,star_one]

theorem slide (U : Config n) (x : Site n) (μ ν : Fin 4) (h : U (advance x μ,ν) = 1) :
    ‖fundamental (U (advance x ν,μ))-fundamental (U (x,μ))‖ ≤
    faceSize U x μ ν + ‖(1:Mat2)-fundamental (U (x,ν))‖ := by
  let A := fundamental (U (x,μ))
  let C := fundamental (U (advance x ν,μ))
  let D := fundamental (U (x,ν))
  let P := plaquette U x μ ν
  have hd : star D * D = 1 := fund_unitaryL _
  have hc : star C * C = 1 := fund_unitaryL _
  have he : P * (D*C) = A := by
    have hp : P = A * star C * star D := by
      unfold P
      rw [plaquette,h,fund_one,Matrix.mul_one]
    rw [hp,Matrix.mul_assoc,← Matrix.mul_assoc (star D),hd,Matrix.one_mul,
      Matrix.mul_assoc,hc,Matrix.mul_one]
  have id : C-A = (1-P)*(D*C) + (1-D)*C := by
    rw [Matrix.sub_mul,Matrix.sub_mul,he,Matrix.one_mul,Matrix.one_mul]
    abel
  change ‖C-A‖ ≤ ‖1-P‖ + ‖1-D‖
  rw [id]
  apply (norm_add_le _ _).trans
  have hD : ‖D‖ = 1 := fund_norm_one _
  have hC : ‖C‖ = 1 := fund_norm_one _
  apply add_le_add
  · apply (norm_mul_le _ _).trans
    simpa only [hD,hC,mul_one] using mul_le_mul_of_nonneg_left (norm_mul_le D C) (norm_nonneg (1-P))
  simpa only [hC,mul_one] using norm_mul_le (1-D) C

def cellSite (x : Site n) (u : Site 3) (μ : Fin 4) :=
  if coord u μ = 2 then advance x μ else x

theorem next_cell (x : Site n) (u : Site 3) (μ : Fin 4) :
    advance (cells n (x,u)) μ = cells n (cellSite x u μ,advance u μ) := by
  apply Block.coord_ext
  intro ν
  rw [coord_step,cell_coord,cell_coord,coord_step,cellSite]
  split_ifs with h k
  · subst ν
    rw [coord_step,if_pos rfl,k,fin_wrap]
    rfl
  · subst ν
    apply fin_internal
    generalize coord u μ = j at *
    fin_cases j <;> first | rfl | exact (k rfl).elim
  · rw [coord_step,if_neg h]
  · rfl

end XuGap.Su2Construction.Exchange
end
