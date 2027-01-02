import ActualFirstGeneratedNativeHtreeFloor432

/-! Positive definite literal generated Htree from the true uniform
floor on its actual finite physical active space. This gives its
ordinary inverse at the same actual permitted generated chart. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeGeneratedHtreePositive432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (P:ℕ)(hPeriod:2*actualFirstNativeFloorRadius432 L P (24*L+5)<(N*2).val)
    (hPatch:∀h x i,|(S h).lift x i|≤(P:ℤ))
    (κ:ℝ)(hκ:0<κ):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    (actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F).PosDef:=by
  classical
  let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
  let A:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
  change (Aᵀ*A).PosDef
  have hinj:Function.Injective A.mulVec:=by
    intro x y he
    have hz:A*ᵥ(x-y)=0:=by rw [Matrix.mulVec_sub,he,sub_self]
    have hdot:(x-y)⬝ᵥ((Aᵀ*A)*ᵥ(x-y))=0:=by
      rw [←Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,dotProduct_zero]
    have h:=actualFirstGeneratedNativeHtreeFloor432 N M L J hL hNM cutF cutN S hardTag midTag P hPeriod hPatch κ hκ (x-y)
    change ∑j,(x-y) j^2≤_*((x-y)⬝ᵥ((Aᵀ*A)*ᵥ(x-y))) at h
    rw [hdot,mul_zero] at h
    have hzero:(x-y)=0:=by
      funext j
      have hj:(x-y) j^2≤∑k,(x-y) k^2:=Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
      have hj':(x-y) j^2≤0:=hj.trans h
      have hh:(x-y) j=0:=by nlinarith [sq_nonneg ((x-y) j)]
      exact hh
    exact sub_eq_zero.mp hzero
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.PosDef.conjTranspose_mul_self A hinj
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedHtreePositive432
