import Step05ActualSelectedOwnWindowUniformInverse432
import Step05ActualFirstRawParentMetric432

/-! Actual first raw physical inverse and varying own-window
column envelope to weighted row/column caps with true original
compound distance and injective raw anchor/orientation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPrincipalPathPower851 XuGap.ActualNativeInverseShell851
  XuGap.ActualResolventExponential851 XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def actualFirstInverseShellCap432 (γ:ℝ):ℝ:=
  Real.exp ((γ/2)*(2*(L:ℝ))/(2*(L:ℝ)))*
    nativeShellConstant ((γ/2)/(2*(L:ℝ)))

theorem actualFirstWeightedEntryToRowCol432
    (hL:0<L)(hNM:N.val=L*M.val)(A:Matrix (FineCol N) (FineCol N) ℝ)
    (γ C:ℝ)(hγ:0<γ)(hC:0≤C)
    (hentry:∀i j,|A i j|≤C*Real.exp (-γ*actualFirstCompoundColumnDist432 N M L cutN i j)):
    (∀i,∑j,weightAbs (actualFirstCompoundColumnDist432 N M L cutN) (γ/2) A i j≤
      C*actualFirstInverseShellCap432 L γ) ∧
    (∀j,∑i,weightAbs (actualFirstCompoundColumnDist432 N M L cutN) (γ/2) A i j≤
      C*actualFirstInverseShellCap432 L γ):=by
  let d:=actualFirstCompoundColumnDist432 N M L cutN
  have hp:∀i j,weightAbs d (γ/2) A i j≤C*Real.exp (-(γ/2)*d i j):=by
    intro i j
    unfold weightAbs
    calc
      _≤(C*Real.exp (-γ*d i j))*Real.exp ((γ/2)*d i j):=
        mul_le_mul_of_nonneg_right (hentry i j) (Real.exp_nonneg _)
      _=_:=by rw [mul_assoc,←Real.exp_add]; congr 2; ring
  have hs:∀i,∑j:FineCol N,Real.exp (-(γ/2)*d i j)≤actualFirstInverseShellCap432 L γ:=by
    intro i
    exact actualFirstRawInverseShell432 N M L cutN hL hNM (γ/2) (by linarith) i
  have hsym:∀i j,d i j=d j i:=by
    intro i j
    exact dist_comm _ _
  constructor
  · intro i
    calc
      _≤∑j:FineCol N,C*Real.exp (-(γ/2)*d i j):=Finset.sum_le_sum (fun j _=>hp i j)
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hs i) hC
  · intro j
    calc
      _≤∑i:FineCol N,C*Real.exp (-(γ/2)*d i j):=Finset.sum_le_sum (fun i _=>hp i j)
      _=∑i:FineCol N,C*Real.exp (-(γ/2)*d j i):=by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsym i j]
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hs j) hC

/-- Both exact actual full A+u and genuine own-window Rtilde
columns share the same fixed inverse rate and same physical shell.
Numerical weighted source hrow is the genuine selected A. -/
theorem actualFirstInverseAndOwnWindowCaps432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (A:Matrix (FineCol N) (FineCol N) ℝ)(O:NativeWindowRoster (FineCol N))
    (m M0 u ρ B:ℝ)(hm:0<m)(hM:m<M0)(hu:0≤u)(hρ:0<ρ)(hB:0≤B)
    (hL:(A-m•(1:Matrix (FineCol N) (FineCol N) ℝ)).PosSemidef)
    (hU:(M0•(1:Matrix (FineCol N) (FineCol N) ℝ)-A).PosSemidef)
    (hrow:∀i,∑j,weightAbs (actualFirstCompoundColumnDist432 N M L cutN) ρ A i j≤B):
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let C:=(M0+u)⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)
    let K:=C*actualFirstInverseShellCap432 L γ
    let d:=actualFirstCompoundColumnDist432 N M L cutN
    ((∀i,∑j,weightAbs d (γ/2) (A+u•1)⁻¹ i j≤K) ∧
      (∀j,∑i,weightAbs d (γ/2) (A+u•1)⁻¹ i j≤K)) ∧
    ((∀i,∑j,weightAbs d (γ/2) (actualRtilde A O u) i j≤K) ∧
      (∀j,∑i,weightAbs d (γ/2) (actualRtilde A O u) i j≤K)):=by
  intro γ C K d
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
  exact ⟨actualFirstWeightedEntryToRowCol432 N M L cutN hLfit hNM _ γ C hγ hC hFull,
    actualFirstWeightedEntryToRowCol432 N M L cutN hLfit hNM _ γ C hγ hC hWindow⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstInverseAndOwnWindowCaps432
