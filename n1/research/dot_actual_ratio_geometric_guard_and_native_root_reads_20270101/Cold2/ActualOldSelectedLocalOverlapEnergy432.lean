import B7ActualOldOrdinaryNativeWindows432
import Step05ActualFirstSelectedGramRowEnergy432

/-! Original OLD actual selected Gram local-overlap absorption.
The genuine local direct dF/ rooted dQ cochain estimate supplies
hLocal on the actual old selected mask; fixed physical read/row
patches supply overlap cards. This native receiver performs the
full active sum and identity completion, not a global no-hole
matrix substitution. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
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

theorem actualOldSelectedPatchOverlapSum432{J:Type}[Fintype J][DecidableEq J]
    (patch:Col→Finset J)(K:ℕ)(f:J→ℝ)(hf:∀j,0≤f j)
    (hcount:∀j,(w.active.filter (fun i=>j∈patch i)).card≤K):
    ∑i∈w.active,∑j∈patch i,f j≤(K:ℝ)*(∑j:J,f j):=by
  classical
  have he:∑i∈w.active,∑j∈patch i,f j=
      ∑j:J,∑i∈w.active,if j∈patch i then f j else 0:=by
    -- Expand the actual inner patch into its indicator on all J.
    calc
      _=∑i∈w.active,∑j:J,if j∈patch i then f j else 0:=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←Finset.sum_filter]
        simp
      _=_:=by rw [Finset.sum_comm]
  rw [he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount j) (hf j)

theorem actualOldSelectedLocalOverlapEnergy432
    (rowPatch:Col→Finset R)(colPatch:Col→Finset Col)
    (Krow Kcol:ℕ)(C ε λ:ℝ)(hC:0<C)(hε:0≤ε)(hλ:0<λ)(hλ1:λ≤1)
    (hscale:2*λ*C*(Krow:ℝ)≤1)(habsorb:ε*(Kcol:ℝ)≤1/2)
    (hrow:∀j,(w.active.filter(fun i=>j∈rowPatch i)).card≤Krow)
    (hcol:∀j,(w.active.filter(fun i=>j∈colPatch i)).card≤Kcol)
    (hLocal:∀v:Col→ℝ,∀i∈w.active,
      (v i)^2≤C*(∑j∈rowPatch i,((B*ᵥv) j)^2)+
        ε*(∑j∈colPatch i,if j∈w.active then (v j)^2 else 0))
    (v:Col→ℝ):
    λ*(∑q:Col,(v q)^2)≤v⬝ᵥ(G*ᵥv):=by
  classical
  apply actualFirstSelectedGram_lower432 w A λ hλ1 _ v
  intro u
  let S:=∑j:Col,if j∈w.active then (u j)^2 else 0
  let E:=∑j:R,((B*ᵥu) j)^2
  have hS:0≤S:=Finset.sum_nonneg (fun j _=>by split_ifs <;> positivity)
  have hE:0≤E:=Finset.sum_nonneg (fun j _=>sq_nonneg _)
  have hr:=actualOldSelectedPatchOverlapSum432 N M L sites r tree rowPatch Krow
    (fun j=>((B*ᵥu) j)^2) (fun j=>sq_nonneg _) hrow
  have hc:=actualOldSelectedPatchOverlapSum432 N M L sites r tree colPatch Kcol
    (fun j=>if j∈w.active then (u j)^2 else 0)
    (fun j=>by split_ifs <;> positivity) hcol
  have hsum:S≤C*(Krow:ℝ)*E+ε*(Kcol:ℝ)*S:=by
    dsimp [S]
    rw [←Finset.sum_filter]
    calc
      _≤∑i∈w.active,(C*(∑j∈rowPatch i,((B*ᵥu) j)^2)+
        ε*(∑j∈colPatch i,if j∈w.active then (u j)^2 else 0)):=
        Finset.sum_le_sum (fun i hi=>hLocal u i hi)
      _≤_:=by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
        exact add_le_add (by simpa [E,mul_assoc] using mul_le_mul_of_nonneg_left hr hC.le)
          (by simpa [S,mul_assoc] using mul_le_mul_of_nonneg_left hc hε)
  have hhalf:S/2≤C*(Krow:ℝ)*E:=by
    nlinarith [mul_le_mul_of_nonneg_right habsorb hS]
  have hmul:=mul_le_mul_of_nonneg_left hhalf (show 0≤2*λ by positivity)
  change λ*S≤E
  nlinarith [mul_le_mul_of_nonneg_right hscale hE]

end Step17Source.Occupied.Marked
