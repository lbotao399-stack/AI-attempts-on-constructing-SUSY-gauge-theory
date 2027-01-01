import ActualOldSelectedLocalOverlapEnergy432

/-! Real PSD floor of the literal old selected Gram, after actual
local-overlap and inactive identity energy proof. No independent
floor is introduced at the covariance receiver. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {Seed R:Type}[Fintype Seed][Fintype R][DecidableEq R]
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (A:Rows Col R)
local notation "w"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "G"=>fullSelectedGram w A
local notation "B"=>actualFirstSelectedRowMatrix432 w A

theorem actualOldSelectedLocalOverlapFloor432
    (rowPatch:Col→Finset R)(colPatch:Col→Finset Col)
    (Krow Kcol:ℕ)(C ε λ:ℝ)(hC:0<C)(hε:0≤ε)(hλ:0<λ)(hλ1:λ≤1)
    (hscale:2*λ*C*(Krow:ℝ)≤1)(habsorb:ε*(Kcol:ℝ)≤1/2)
    (hrow:∀j,(w.active.filter(fun i=>j∈rowPatch i)).card≤Krow)
    (hcol:∀j,(w.active.filter(fun i=>j∈colPatch i)).card≤Kcol)
    (hLocal:∀v:Col→ℝ,∀i∈w.active,
      (v i)^2≤C*(∑j∈rowPatch i,((B*ᵥv) j)^2)+
        ε*(∑j∈colPatch i,if j∈w.active then (v j)^2 else 0)):
    (G-λ•(1:Matrix Col Col ℝ)).PosSemidef:=by
  classical
  refine ⟨?_,?_⟩
  · change (G-λ•(1:Matrix Col Col ℝ))ᴴ=_
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,Matrix.sub_apply,Matrix.smul_apply,
      fullSelectedGram,smul_eq_mul]
    by_cases hi:i=j
    · subst j;rfl
    · simp [hi,Ne.symm hi,mul_comm,Matrix.one_apply]
  · intro v
    have h:=actualOldSelectedLocalOverlapEnergy432 N M L sites r tree A rowPatch colPatch
      Krow Kcol C ε λ hC hε hλ hλ1 hscale habsorb hrow hcol hLocal v
    change 0≤star v⬝ᵥ((G-λ•(1:Matrix Col Col ℝ))*ᵥv)
    rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub]
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul]
    have hs:(∑q:Col,v q*(λ*v q))=λ*(∑q:Col,(v q)^2):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _;ring
    rw [hs]
    exact sub_nonneg.mpr h

end
end Step17Source.Occupied.Marked
