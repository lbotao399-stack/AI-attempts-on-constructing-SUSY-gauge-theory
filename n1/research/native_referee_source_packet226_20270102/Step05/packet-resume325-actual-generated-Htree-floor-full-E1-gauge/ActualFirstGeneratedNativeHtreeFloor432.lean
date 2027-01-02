import ActualFirstPermittedGeneratedNativeForest432
import ActualFirstNativeHtreeUniformFloorUltra432

/-! Before-period Htree floor on the actual permitted generated compound
forest, not an independently supplied path forest or root relation. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstGeneratedNativeHtreeFloor432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (Ppatch:ℕ)(hPeriod:2*actualFirstNativeFloorRadius432 L Ppatch (24*L+5)<(N*2).val)
    (hPatch:∀h x i,|(S h).lift x i|≤(Ppatch:ℤ))
    (κ:ℝ)(hκ:0<κ):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    ∀x:↥(actualFirstNativeTreeActive432 N F)→ℝ,
      ∑j,x j^2≤actualFirstNativeHtreeFloorConstant432 L Ppatch (24*L+5) κ*
       (x⬝ᵥ(actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F*ᵥx)):=by
  let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
  dsimp only
  intro x
  apply actualFirstNativeUncutHtreeUniformFloor432 N M L J hL hNM cutF cutN S F Ppatch (24*L+5)
    hPeriod (by rfl) _ hPatch κ hκ x
  intro y
  exact actualFirstPermittedGeneratedNativeRoot432 N M L hL hNM cutF cutN hardTag midTag y
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstGeneratedNativeHtreeFloor432
