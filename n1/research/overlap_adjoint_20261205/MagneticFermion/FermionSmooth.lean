import FermionTransfer
import BasedLoop
import XuGap.ActualNativeAxisOrder

/-!
# The displacement of the four centered boxes in the original P coordinates
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot SU2 coord advance)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeAxisOrder (AxisOrder orderWord orderWord_displacement)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_unitaryR)
open XuGap.ActualU1SourceWellDefinedU01 (adjColor_continuous)
variable {n m : ℕ} [NeZero n] [NeZero m]
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000


def translate (n : ℕ) [NeZero n] (z : Index) : Equiv.Perm (Site n) :=
  (nativeIndex n).trans ((Equiv.addRight (fun i => (z i : Fin n))).trans (nativeIndex n).symm)

theorem translate_entry (x : Site n) (z : Index) (i : Fin 4) :
    coord (translate n z x) i = coord x i + (z i : Fin n) := by
  exact congrFun ((nativeIndex n).apply_symm_apply _) i

theorem neighbor_entry (x : Site n) (s : Step) (i : Fin 4) :
    coord (neighbor x s) i = coord x i + (stepVector s i : Fin n) := by
  rcases s with ⟨k,b⟩
  cases b <;> fin_cases i <;> simp [neighbor,retreat,advance,coord,stepVector,
    sub_eq_add_neg,eq_comm]
  all_goals split <;> simp

theorem end_entry (x : Site n) (p : List Step) (i : Fin 4) :
    coord (endSite p x) i = coord x i + (displacement stepVector p i : Fin n) := by
  induction p generalizing x with
  | nil => simp [endSite,displacement]
  | cons a p ih =>
    rw [endSite,ih,neighbor_entry]
    simp [displacement,add_assoc]

def offsets (x : Site m) : Index := fun i => (coord x i).val
def centeredBox (x : Site m) : Index := fun i => offsets x i - ((m/2:ℕ):ℤ)
abbrev Placement (m : ℕ) := Site m × Site m × Site m × AxisOrder
def bias (q : Placement m) : Index := fun i =>
  centeredBox q.1 i + centeredBox q.2.1 i + centeredBox q.2.2.1 i - ((m/2:ℕ):ℤ)
def placed (n m : ℕ) [NeZero n] [NeZero m] (q : Placement m) :=
  (tileGrid n m).trans (translate (n*m) (bias q))

def route (q : Placement m) (r : Site m) := orderWord (bias q + offsets r) q.2.2.2

omit [NeZero m] in
theorem four_boxes (q : Placement m) (r : Site m) :
    displacement stepVector (route q r) =
      centeredBox q.1 + centeredBox q.2.1 + centeredBox q.2.2.1 + centeredBox r := by
  rw [route,orderWord_displacement]
  funext i
  simp only [Pi.add_apply,bias,centeredBox]
  ring

theorem placed_end (q : Placement m) (x : Site n) (r : Site m) :
    endSite (route q r) (baseSite m x) = placed n m q (x,r) := by
  apply (nativeIndex _).injective
  funext i
  change coord _ i = coord (translate (n*m) (bias q) (tileGrid n m (x,r))) i
  rw [end_entry,route,orderWord_displacement,translate_entry,Pi.add_apply,Int.cast_add,
    offsets,Int.cast_natCast]
  have h : coord (tileGrid n m (x,r)) i =
      coord (baseSite m x) i + ((coord r i).val : Fin (n*m)) := by
    apply Fin.ext
    rw [Fin.val_add,base_coord,Fin.val_natCast,Nat.add_mod_mod,
      Nat.mod_eq_of_lt (width_lt x i (coord r i).isLt),tile_val,add_comm]
  rw [h]
  abel

theorem path_continuous (x : Site n) (p : List Step) :
    Continuous fun U : Config n => pathProduct U p x := by
  induction p generalizing x with
  | nil => exact continuous_const
  | cons a p ih =>
    simp only [pathProduct]
    apply Continuous.mul _ (ih _)
    simp only [carry,seam]
    split_ifs
    · exact (continuous_apply _).mul continuous_const
    exact ((continuous_apply _).mul continuous_const).inv

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.translate_entry
#print axioms XuGap.MagneticGrid.Centered.neighbor_entry
#print axioms XuGap.MagneticGrid.Centered.end_entry
#print axioms XuGap.MagneticGrid.Centered.four_boxes
#print axioms XuGap.MagneticGrid.Centered.placed_end
#print axioms XuGap.MagneticGrid.Centered.path_continuous

/-!
# The four-fold centered P column with its signed path order and fitted wave
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot SU2 coord advance)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeAxisOrder (AxisOrder orderWord orderWord_displacement)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_unitaryR)
open XuGap.ActualU1SourceWellDefinedU01 (adjColor_continuous)
variable {n m : ℕ} [NeZero n] [NeZero m]
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000

variable (z : ℝ) (U : Config (n*m))

def shiftedRows (n m : ℕ) [NeZero n] [NeZero m] (z : ℝ) (U : Config (n*m))
    (q : Placement m) :=
  tiles (placed n m q) (fun x r => pathProduct U (route q r) (baseSite m x))
    (Real.exp (z/2) * weight m)

def smoothRows (n m : ℕ) [NeZero n] [NeZero m] (z : ℝ) (U : Config (n*m)) :=
  meanRows (shiftedRows n m z U)

theorem shifted_entry (q : Placement m) (x : Site n) (r : Site m)
    (i : Slot n) (j : Fin 4) (k : Fin 3) :
    shiftedRows n m z U q i (endSite (route q r) (baseSite m x),j,k) =
      if i.1 = x ∧ i.2.1 = j then (↑(Real.exp (z/2) * weight m):ℂ) *
        adMatrix (pathProduct U (route q r) (baseSite m x)) i.2.2 k else 0 := by
  rw [placed_end,shiftedRows,tiles_at]

theorem shifted_gram (q : Placement m) :
    scaledRows (shiftedRows n m z U q) (Real.exp z / m) := by
  have e : (Real.exp (z/2))^2 = Real.exp z := by rw [sq,←Real.exp_add,add_halves]
  have g : (m:ℝ)^4 * (Real.exp (z/2) * weight m)^2 = Real.exp z / m := by
    rw [mul_pow,e,mul_left_comm,weight_sq,div_eq_mul_inv]
  rw [←g]
  exact tiles_gram _ _ _

theorem smooth_dilation : dilation (smoothRows n m z U) (Real.exp z / m) :=
  mean_dilation _ (shifted_gram z U)

theorem shifted_continuous (q : Placement m) (i : Slot n) (j : Slot (n*m)) :
    Continuous (fun U => shiftedRows n m z U q i j) := by
  unfold shiftedRows tiles adMatrix
  split_ifs
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((adjColor_continuous _ _).comp (path_continuous _ _)))
  exact continuous_const

theorem smooth_continuous (i : Slot n) (j : Slot (n*m)) :
    Continuous (fun U => smoothRows n m z U i j) := by
  simp only [smoothRows,meanRows,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  exact continuous_const.mul (continuous_finset_sum _ fun q _ => shifted_continuous z q i j)

def Layer.smooth (n m L : ℕ) [NeZero n] [NeZero m] [NeZero L] (side : n = m*L)
    (z : ℝ) (p : Real.exp z ≤ L) : Layer n m := by
  subst n
  exact ⟨smoothRows m L z,Real.exp z / L,by positivity,
    (div_le_one (Nat.cast_pos.mpr (NeZero.pos L))).mpr p,
    smooth_dilation z, smooth_continuous z⟩

omit [NeZero n] [NeZero m] in
theorem Layer.smooth_r (n m L : ℕ) [NeZero n] [NeZero m] [NeZero L] (side : n = m*L)
    (p : Real.exp z ≤ L) : (Layer.smooth n m L side z p).r = Real.exp z / L := by
  subst n
  rfl

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.shifted_entry
#print axioms XuGap.MagneticGrid.Centered.shifted_gram
#print axioms XuGap.MagneticGrid.Centered.smooth_dilation
#print axioms XuGap.MagneticGrid.Centered.shifted_continuous
#print axioms XuGap.MagneticGrid.Centered.smooth_continuous
#print axioms XuGap.MagneticGrid.Centered.Layer.smooth_r
