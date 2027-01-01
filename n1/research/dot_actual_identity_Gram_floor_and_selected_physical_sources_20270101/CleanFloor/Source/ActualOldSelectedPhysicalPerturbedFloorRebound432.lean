import ActualOldNativeSelectedLocalPerturbationDecisionRebound432
import ActualOldSelectedPhysicalLocalOverlapFloorRebound432

/-! Literal old selected Gram floor from actual local flat row
Poincare and per-entry curved-minus-flat price. Physical overlap
is computed by the original raw parent metric, no independent
local hLocal or global gap hypothesis. Actual measured flat row
and true local derivative receipts remain required. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local instance : DecidableEq Col:=Classical.decEq _
variable {Seed R:Type}[Fintype Seed][Fintype R][DecidableEq R]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
set_option maxHeartbeats 1500000

theorem actualOldSelectedPhysicalPerturbedFloor432
    (hL:0<L)(hNM:N.val=L*M.val)(A:Rows Col R)
    (rowPatch:Col→Finset R)(colPatch:Col→Finset Col)
    (flat:Col→Matrix R Col ℝ)(rowAnchor:R→NativeSite M.val)
    (D C δ lam:ℝ)(Krow Kcol:ℕ)
    (hC:0<C)(hδ:0≤δ)(hlam:0<lam)(hlam1:lam≤1)
    (hscale:2*lam*(2*C)*(actualOldNativeLocalOverlapCap432 L D:ℝ)≤1)
    (habsorb:(2*C*(Krow:ℝ)*(Kcol:ℝ)*δ^2)*(actualOldNativeLocalOverlapCap432 L D:ℝ)≤1/2)
    (hrow:∀i j,j∈rowPatch i→dist (nativeCenteredParent (m:=M.val) L i.1.1) (rowAnchor j)≤D)
    (hcol:∀i q,q∈colPatch i→dist (nativeCenteredParent (m:=M.val) L i.1.1)
      (nativeCenteredParent (m:=M.val) L q.1.1)≤D)
    (hrowCard:∀i,(rowPatch i).card≤Krow)(hcolCard:∀i,(colPatch i).card≤Kcol)
    (hFlat:∀ v:Col→ℝ,∀i∈(Win).active,
      (v i)^2≤C*(∑j∈rowPatch i,((flat i *ᵥ v) j)^2))
    (hOutside:∀i j,j∈rowPatch i→∀q,
      q∉colPatch i ∨ q∉(Win).active→(actualFirstSelectedRowMatrix432 Win A-flat i) j q=0)
    (hDiff:∀i j,j∈rowPatch i→∀q∈colPatch i,
      |(actualFirstSelectedRowMatrix432 Win A-flat i) j q|≤δ):
    (fullSelectedGram (Win) A-lam•(1:Matrix Col Col ℝ)).PosSemidef:=by
  classical
  apply actualOldSelectedPhysicalLocalOverlapFloor432 N M L sites r tree hL hNM A
    rowPatch colPatch rowAnchor D (2*C) (2*C*(Krow:ℝ)*(Kcol:ℝ)*δ^2) lam
    (by positivity) (by positivity) hlam hlam1 hscale habsorb hrow hcol
  intro v i hi
  exact actualOldSelectedLocalPerturbationDecision432 N M L sites r tree
    (dCol:=Classical.decEq _) A rowPatch colPatch flat Krow Kcol C δ hC.le hδ
    hrowCard hcolCard hFlat hOutside hDiff v i hi

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSelectedPhysicalPerturbedFloor432
