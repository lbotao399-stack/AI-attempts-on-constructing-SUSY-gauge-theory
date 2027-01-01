import ActualOldNativePhysicalParentMetricUnified432
import ActualOldNativeSelectedOwnWindowUniformInverseUnified432

/-! Actual old single-grid native weighted row/column inverse caps.
Reuse the genuine generic resolvent theorem for each whole physical
A and own principal window. No first hard2 metric, no arbitrary
independently fitted inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPrincipalPathPower851 XuGap.ActualNativeInverseShell851
  XuGap.ActualResolventExponential851 XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L

def actualOldNativeInverseShellCap432 (γ:ℝ):ℝ:=
  Real.exp ((γ/2)*(L:ℝ)/(L:ℝ))*nativeShellConstant ((γ/2)/(L:ℝ))

theorem actualOldNativeWeightedEntryToRowCol432
    (hL:0<L)(hNM:N.val=L*M.val)(A:Matrix Col Col ℝ)
    (γ C:ℝ)(hγ:0<γ)(hC:0≤C)
    (hentry:∀i j,|A i j|≤C*Real.exp (-γ*d i j)):
    (∀i,∑j,weightAbs d (γ/2) A i j≤C*actualOldNativeInverseShellCap432 L γ)∧
    (∀j,∑i,weightAbs d (γ/2) A i j≤C*actualOldNativeInverseShellCap432 L γ):=by
  have hp:∀i j,weightAbs d (γ/2) A i j≤C*Real.exp (-(γ/2)*d i j):=by
    intro i j
    unfold weightAbs
    calc
      _≤(C*Real.exp (-γ*d i j))*Real.exp ((γ/2)*d i j):=
        mul_le_mul_of_nonneg_right (hentry i j) (Real.exp_nonneg _)
      _=_:=by rw [mul_assoc,←Real.exp_add];congr 2;ring
  have hs:∀i,∑j:Col,Real.exp (-(γ/2)*d i j)≤actualOldNativeInverseShellCap432 L γ:=by
    intro i
    exact actualOldNativeColumnShell432 N M L hL hNM (γ/2) (by linarith) i
  have hsym:∀i j,d i j=d j i:=by intro i j;exact dist_comm _ _
  constructor
  · intro i
    calc
      _≤∑j:Col,C*Real.exp (-(γ/2)*d i j):=Finset.sum_le_sum (fun j _=>hp i j)
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hs i) hC
  · intro j
    calc
      _≤∑i:Col,C*Real.exp (-(γ/2)*d i j):=Finset.sum_le_sum (fun i _=>hp i j)
      _=∑i:Col,C*Real.exp (-(γ/2)*d j i):=by
        apply Finset.sum_congr rfl;intro i _;rw [hsym i j]
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hs j) hC

theorem actualOldNativeInverseAndOwnWindowCaps432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (A:Matrix Col Col ℝ)(O:NativeWindowRoster Col)
    (m M0 u ρ B:ℝ)(hm:0<m)(hM:m<M0)(hu:0≤u)(hρ:0<ρ)(hB:0≤B)
    (hL:(A-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hU:(M0•(1:Matrix Col Col ℝ)-A).PosSemidef)
    (hrow:∀i,∑j,weightAbs d ρ A i j≤B):
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let C:=(M0+u)⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)
    let K:=C*actualOldNativeInverseShellCap432 L γ
    ((∀i,∑j,weightAbs d (γ/2) (A+u•1)⁻¹ i j≤K) ∧
      (∀j,∑i,weightAbs d (γ/2) (A+u•1)⁻¹ i j≤K)) ∧
    ((∀i,∑j,weightAbs d (γ/2) (actualRtilde A O u) i j≤K) ∧
      (∀j,∑i,weightAbs d (γ/2) (actualRtilde A O u) i j≤K)):=by
  intro γ C K
  have hMp:=hm.trans hM
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hC:0≤C:=by
    dsimp [C,splitConstant,splitAlpha]
    have hl:0≤Real.log (1+B/M0):=Real.log_nonneg hW
    positivity
  have hz:∀i,d i i=0:=fun _=>dist_self _
  have hd:∀i j,0≤d i j:=fun _ _=>dist_nonneg
  have htri:∀i j k,d i j≤d i k+d k j:=fun _ _ _=>dist_triangle _ _ _
  have hFull:∀i j,|((A+u•1)⁻¹) i j|≤C*Real.exp (-γ*d i j):=fun i j=>
    actualResolventUniformExp A m M0 u hm hM hu hL hU d ρ B hρ hB hz hd htri hrow i j
  have hWindow:∀i j,|actualRtilde A O u i j|≤C*Real.exp (-γ*d i j):=fun i j=>
    actualSelectedOwnWindowUniformInverse432 A O m M0 u hm hM hu hL hU d ρ B hρ hB
      hz hd htri hrow i j
  exact ⟨actualOldNativeWeightedEntryToRowCol432 N M L hLfit hNM _ γ C hγ hC hFull,
    actualOldNativeWeightedEntryToRowCol432 N M L hLfit hNM _ γ C hγ hC hWindow⟩

end Step17Source.Occupied.Marked
