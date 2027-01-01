import ActualOldNativeSelectedOwnWindowUniformInverseUnified432
import ActualOldNativeMidpointParentBoundUnified432
/-! Original selected inverse: extend the existing center-column
receiver to ALL entries of the same genuine principal patch. This
is needed for intermediate indices in the original ordered inverse
word expansion. No independent local hypothetical Gram. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualResolventExponential851 XuGap.ActualPrincipalWeightedDefect851
  XuGap.ActualPrincipalGramSpectral851 XuGap.ActualPrincipalPathPower851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix.Norms.L2Operator
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "O" r:arg =>actualOldNativeCanonicalWindowRoster432 N L r
local notation "d" =>actualOldNativeColumnDist432 N M L
local instance (r:ℝ)(i:Col):DecidableEq ((O r).patch i):=fun a b=>a.instDecidableEq b

theorem actualOldNativeCanonicalOwnWindowMargin432(hL:0<L)(hNM:N.val=L*M.val)
    (r:ℝ)(hr:200≤r)(i j:Col)(hj:j∉(O r).patch i):
    r/25≤d j i:=by
  have h:=actualOldNativeOwnWindowExterior432 N M L hL hNM r hr i j hj
  unfold actualOldNativeColumnDist432 at *
  rw [dist_comm] at h
  exact h.le

theorem actualOldNativeCanonicalOwnWindowAllEntry432 (A:Matrix Col Col ℝ)(r m M0:ℝ)
    (hm:0<m)(hM:m<M0)
    (hL:(A-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hU:(M0•(1:Matrix Col Col ℝ)-A).PosSemidef)
    (ρ B:ℝ)(hρ:0<ρ)(hB:0≤B)
    (hrow:∀i,∑j:Col,weightAbs d ρ A i j≤B):
    let q:=(M0-m)/M0
    let W:=1+B/M0
    let γ:=splitRate ρ W q
    let C:=max 1 M0⁻¹ * splitConstant ρ W q
    (∀x y:Col,|(A⁻¹) x y|≤C*Real.exp (-γ*d x y))∧
    (∀u:ℝ,0≤u→∀i:Col,∀x y:(O r).patch i,
      |((actualLocalGram A (O r) u i)⁻¹) x y|≤C/(1+u)*Real.exp (-γ*d x.val y.val)):=by
  intro q W γ C
  have hM0:0<M0:=hm.trans hM
  have hW:1≤W:=by dsimp [W];linarith [div_nonneg hB hM0.le]
  have hq:0<q:=by dsimp [q];exact div_pos (by linarith) hM0
  have hql:q<1:=by dsimp [q];apply (div_lt_iff₀ hM0).mpr;linarith
  have hk:0≤splitConstant ρ W q:=by
    have h1:0<1-q:=sub_pos.mpr hql
    have hW0:0<W:=lt_of_lt_of_le zero_lt_one hW
    have hWlog:0≤Real.log W:=Real.log_nonneg hW
    unfold splitConstant splitAlpha
    positivity
  have hz(i:Col):d i i=0:=by unfold actualOldNativeColumnDist432;exact dist_self _
  have hd(i j:Col):0≤d i j:=by unfold actualOldNativeColumnDist432;exact dist_nonneg
  have htri(i j k:Col):d i j≤d i k+d k j:=by unfold actualOldNativeColumnDist432;exact dist_triangle _ _ _
  have hscale(u:ℝ)(hu:0≤u):(M0+u)⁻¹≤max 1 M0⁻¹/(1+u):=by
    have hs:0<M0+u:=by linarith
    have ht:0<1+u:=by linarith
    apply (le_div_iff₀ ht).mpr
    rw [inv_eq_one_div,div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ hs).mpr
    have h1:M0⁻¹≤max 1 M0⁻¹:=le_max_right _ _
    have h2:(1:ℝ)≤max 1 M0⁻¹:=le_max_left _ _
    have h3:1≤max 1 M0⁻¹*M0:=by
      have h:=mul_le_mul_of_nonneg_right h1 hM0.le
      rw [inv_mul_cancel₀ hM0.ne'] at h
      exact h
    nlinarith [mul_le_mul_of_nonneg_right h2 hu]
  constructor
  · intro x y
    have h:=actualResolventUniformExp A m M0 0 hm hM le_rfl hL hU d ρ B hρ hB hz hd htri hrow x y
    simp only [zero_smul,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hk) (Real.exp_nonneg _))
  · intro u hu i x y
    letI:Nonempty ((O r).patch i):=⟨(O r).index i⟩
    have hp:=actualPrincipalBounds A ((O r).embed i) m M0 hL hU
    have hh:=actualResolventUniformExp (actualWindow A ((O r).embed i)) m M0 u
      hm hM hu hp.1 hp.2 (fun x y=>d ((O r).embed i x) ((O r).embed i y)) ρ B
      hρ hB (fun x=>hz _) (fun x y=>hd _ _) (fun x y z=>htri _ _ _)
      (actualWindowWeightedRow A ((O r).embed i) d ρ B hrow) x y
    rw [actualSelectedLocalGramShift432]
    apply hh.trans
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hscale u hu) hk) (Real.exp_nonneg _)).trans_eq (by
      change (max 1 M0⁻¹/(1+u))*splitConstant ρ W q*Real.exp (-γ*d x.val y.val)=
        C/(1+u)*Real.exp (-γ*d x.val y.val)
      unfold C
      ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalOwnWindowMargin432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalOwnWindowAllEntry432
