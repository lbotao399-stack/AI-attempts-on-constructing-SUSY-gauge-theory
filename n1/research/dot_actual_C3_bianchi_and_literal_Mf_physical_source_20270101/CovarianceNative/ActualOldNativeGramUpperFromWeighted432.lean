import ActualOldGlobalNativeCovarianceFromPhysicalFloorBridge432

/-! Same actual full selected Gram is Hermitian by literal
active column product + inactive identity. Its true weighted
row/col cap yields a spectral upper M=B+2 directly, no independent
upper floor supplier. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowDecay851 XuGap.ActualRowColQuadratic851 XuGap.ActualPrincipalPathPower851
open scoped BigOperators Matrix
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]
theorem actualOldFullSelectedGramHermitian432(w:Windows I G)(A:Rows G R):
    (fullSelectedGram w A).IsHermitian:=by
  classical
  ext i j
  change star (fullSelectedGram w A j i)=fullSelectedGram w A i j
  simp only [star_trivial,fullSelectedGram]
  by_cases h:i=j
  · subst j
    rfl
  · simp [h,Ne.symm h,mul_comm]

variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed RR:Type}[Fintype Seed][Fintype RR]
theorem actualOldNativeGramUpperFromWeighted432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (A:Rows Col RR)(ρ B:ℝ)(hρ:0≤ρ)
    (haR:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (haC:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B):
    ((B+2)•(1:Matrix Col Col ℝ)-fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A).PosSemidef:=by
  let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
  let G:=fullSelectedGram w A
  have hG:G.IsHermitian:=actualOldFullSelectedGramHermitian432 w A
  have h:=actualWeightedToRowCol G d ρ B hρ (fun _ _=>dist_nonneg) haR haC
  have hr:rowCap G (B+2):=fun i=>(h.1 i).trans (by linarith)
  have hc:colCap G (B+2):=fun i=>(h.2 i).trans (by linarith)
  exact (actualSymmetricRowColBounds G (B+2) hG hr hc).1

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGramUpperFromWeighted432
