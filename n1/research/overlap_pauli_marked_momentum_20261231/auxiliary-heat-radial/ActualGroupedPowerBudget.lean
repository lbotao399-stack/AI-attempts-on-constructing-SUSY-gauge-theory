import ActualSiteBlockRows

/-! Literal rotation/Heat grouped power replacement n=jk+r.
Choose the fixed grouping scale k and a positive site-endpoint rate
from the actual q=511/512. The ungrouped fewer-than-k powers have a
global uniform bound from the owner's unconditional Wilson bound 13.
No gap is asserted on arbitrary arrays. Read-ball labels of each
grouped factor must still be kept for the later connected mark proof. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Radial
open Paper Matrix YM.CF YM.CF.Lat Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

/-- Polynomial site-volume growth is absorbed by the strictly
larger geometric constant, using the exact source coefficient. -/
theorem choose_group_size {q0:ℝ} (hq0:rho<q0) :
    ∃ k:ℕ, 0<k ∧ 2*Real.sqrt 12*(4*(k:ℝ)+1)^4*rho^k<q0^k := by
  have hq:0<q0 := rho_pos.trans hq0
  let r:=rho/q0
  have hr:0<r:=div_pos rho_pos hq
  have hr1:r<1 := (div_lt_one hq).mpr hq0
  have hM (m:ℕ) : Summable (fun k:ℕ=>(k:ℝ)^m*r^k) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by rw [Real.norm_eq_abs,abs_of_pos hr]; exact hr1)
  have hsum:=((((hM 4).mul_left 256).add ((hM 3).mul_left 256)).add
    ((hM 2).mul_left 96) |>.add ((hM 1).mul_left 16) |>.add (hM 0)).mul_left (2*Real.sqrt 12)
  have hs : Summable (fun k:ℕ=>2*Real.sqrt 12*(4*(k:ℝ)+1)^4*r^k) := by
    refine hsum.congr ?_
    intro k
    simp only [pow_zero,pow_one]
    ring
  have hlt := hs.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0:ℝ)<1)
  obtain ⟨K,hK⟩:=Filter.eventually_atTop.1 hlt
  let k:=K+1
  refine ⟨k,by omega,?_⟩
  have h := hK k (by dsimp [k]; omega)
  dsimp [r] at h
  rw [div_pow,←mul_div_assoc] at h
  simpa only [one_mul] using (div_lt_iff₀ (pow_pos hq k)).mp h

def groupedRate (q0 q1:ℝ) : ℝ := Real.log (q1/q0)/2

theorem groupedRate_pos {q0 q1:ℝ} (hq0:0<q0) (h01:q0<q1) : 0<groupedRate q0 q1 :=
  half_pos (Real.log_pos ((lt_div_iff₀ hq0).mpr (by rwa [one_mul])))

theorem groupedRate_exp {q0 q1:ℝ} (hq0:0<q0) (h01:q0<q1) (k:ℕ) :
    Real.exp (groupedRate q0 q1*(2*(k:ℝ)))=(q1/q0)^k := by
  unfold groupedRate
  rw [show Real.log (q1/q0)/2*(2*(k:ℝ))=(k:ℝ)*Real.log (q1/q0) by ring,
    Real.exp_nat_mul,Real.exp_log (div_pos (hq0.trans h01) hq0)]

/-- The source's uniform block contraction, with positive actual
spatial rate, for every link array. -/
theorem chosen_group_contraction {q0 q1:ℝ} (hq0:rho<q0) (h01:q0<q1) (hq1:q1<1) :
    ∃ k:ℕ,0<k ∧ q1^k<1 ∧ ∃ s:ℝ,0<s ∧
    ∀ (N:ℕ+) (cut:Paper.Lattice N) (U:GaugeField N),
      BlockRows s (q1^k) (clippedSlackPower cut U k) ∧ BlockCols s (q1^k) (clippedSlackPower cut U k) := by
  obtain ⟨k,hk,hk0⟩:=choose_group_size hq0
  have hq:0<q0:=rho_pos.trans hq0
  let s:=groupedRate q0 q1
  have hs:=groupedRate_pos hq h01
  refine ⟨k,hk,pow_lt_one₀ (hq.trans h01).le hq1 (by omega),s,hs,fun N cut U=>?_⟩
  have hr:=clippedSlack_power_rows cut U k hs.le
  have hc:=clippedSlack_power_cols cut U k hs.le
  have hB:(4*(k:ℝ)+1)^4*(2*Real.sqrt 12*rho^k)*Real.exp (s*(2*k))≤q1^k := by
    rw [show s*(2*(k:ℝ))=groupedRate q0 q1*(2*(k:ℝ)) by rfl,groupedRate_exp hq h01]
    calc
      _=(2*Real.sqrt 12*(4*(k:ℝ)+1)^4*rho^k)*(q1/q0)^k := by ring
      _≤q0^k*(q1/q0)^k := mul_le_mul_of_nonneg_right hk0.le (pow_nonneg (div_nonneg (hq.trans h01).le hq.le) _)
      _=q1^k := by
        rw [←mul_pow]
        congr 1
        field_simp
  exact ⟨fun x=>(hr x).trans hB,fun x=>(hc x).trans hB⟩

theorem H_norm_unrestricted (cut:Paper.Lattice N) (U:GaugeField N) : ‖actualH cut U‖≤13 := by
  unfold actualH
  rw [←Paper.hermitian_is]
  exact (frame Paper.adjointHom U cut).bounded

theorem slack_norm_unrestricted (cut:Paper.Lattice N) (U:GaugeField N) : ‖slack (actualH cut U)‖≤2 := by
  unfold slack
  apply (norm_sub_le ..).trans
  rw [norm_one,norm_smul,Real.norm_eq_abs,show |(1/256:ℝ)|=1/256 by norm_num]
  have h:‖actualH cut U^2‖≤13^2 :=
    (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (H_norm_unrestricted cut U) _)
  linarith

theorem unclippedSlackBlock_hs (cut:Paper.Lattice N) (U:GaugeField N) (r:ℕ)
    (x y:Paper.Lattice N) :
    hsNorm (siteBlock (slack (actualH cut U)^r) x y)≤Real.sqrt 12*2^r := by
  have hn:‖slack (actualH cut U)^r‖≤2^r :=
    (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (slack_norm_unrestricted cut U) _)
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  rw [hsNorm_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤12)]
  exact (siteBlock_hsSq_le _ _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn _) (by norm_num))

def remainderCost (s:ℝ) (k:ℕ) : ℝ :=
  (4*(k:ℝ)+1)^4*(Real.sqrt 12*2^k)*Real.exp (s*(2*k))

theorem remainderCost_nonneg (s:ℝ) (k:ℕ) : 0≤remainderCost s k := by unfold remainderCost; positivity

theorem remainderCost_mono {s:ℝ} (hs:0≤s) {r k:ℕ} (hr:r≤k) :
    remainderCost s r≤remainderCost s k := by
  unfold remainderCost
  have h : (r:ℝ)≤k:=by exact_mod_cast hr
  have h1 : (4*(r:ℝ)+1)^4≤(4*(k:ℝ)+1)^4 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have h2 : (2:ℝ)^r≤2^k:=pow_le_pow_right₀ (by norm_num) hr
  have h3:Real.exp (s*(2*r))≤Real.exp (s*(2*k)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by gcongr) hs)
  gcongr

theorem remainder_rows (cut:Paper.Lattice N) (U:GaugeField N) (r k:ℕ) {s:ℝ} (hs:0≤s) (hr:r≤k) :
    BlockRows s (remainderCost s k) (slack (actualH cut U)^r) := by
  have hh:=block_rows_bounded_support hs (by positivity : 0≤Real.sqrt 12*2^r) (2*r)
    (A:=slack (actualH cut U)^r)
    (fun x y h=>by
      ext p q
      exact (actualSlackPower_strict cut r).stops U (x,p) (y,q) (by change r*2<Paper.distance x y; omega))
    (unclippedSlackBlock_hs cut U r)
  have he:(2*((2*r:ℕ):ℝ)+1)^4*(Real.sqrt 12*2^r)*Real.exp (s*(2*r:ℕ))=remainderCost s r := by
    unfold remainderCost
    push_cast
    ring
  rw [he] at hh
  exact fun x=>(hh x).trans (remainderCost_mono hs hr)

theorem remainder_cols (cut:Paper.Lattice N) (U:GaugeField N) (r k:ℕ) {s:ℝ} (hs:0≤s) (hr:r≤k) :
    BlockCols s (remainderCost s k) (slack (actualH cut U)^r) := by
  apply block_rows_star.mp
  rw [(actualSlackPower_selfadjoint cut U r).star_eq]
  exact remainder_rows cut U r k hs hr

/-- Source's exact n=jk+r replacement power: grouped blocks before
unclipped remaining powers. On support it is literally T^n. -/
def replacedSlackPower (cut:Paper.Lattice N) (U:GaugeField N) (k n:ℕ) : FieldOp N :=
  clippedSlackPower cut U k^(n/k)*(slack (actualH cut U))^(n%k)

theorem replacedSlackPower_regular_eq (cut:Paper.Lattice N) (U:GaugeField N) (h:Regular U) (k n:ℕ) :
    replacedSlackPower cut U k n=slack (actualH cut U)^n := by
  unfold replacedSlackPower
  rw [clippedSlackPower_regular_eq cut U h k,←pow_mul,←pow_add,Nat.div_add_mod]

theorem replacedSlackPower_closed_support_eq (β:ℝ) {c:SU2→ℝ} (hc:IsCutoff c)
    (cut:Paper.Lattice N) (U:GaugeField (N*2))
    (hU:U∈closure {V:GaugeField (N*2)|wilsonWeight β c V≠0}) (k n:ℕ) :
    replacedSlackPower cut (fermionLinks U) k n=slack (actualH cut (fermionLinks U))^n :=
  replacedSlackPower_regular_eq cut _ (closed_weight_support_regular β hc U hU) k n

def replacedCost (s q:ℝ) (k:ℕ) : ℝ := Real.sqrt 12*remainderCost s k/(q^k)

theorem div_power_bound {q:ℝ} (hq:0<q) (hq1:q≤1) {k:ℕ} (hk:0<k) (n:ℕ) :
    q^(k*(n/k))≤q^n/q^k := by
  apply (le_div_iff₀ (pow_pos hq _)).mpr
  have he:q^n=q^(k*(n/k))*q^(n%k) := by
    rw [←pow_add,Nat.div_add_mod]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
  have hm:n%k≤k:=(Nat.mod_lt _ hk).le
  have hpow:q^k=q^(n%k)*q^(k-n%k) := by rw [←pow_add,Nat.add_sub_of_le hm]
  rw [hpow]
  exact mul_le_of_le_one_right (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq1)

theorem replacedSlack_rows (cut:Paper.Lattice N) (U:GaugeField N) {s q:ℝ} (hs:0≤s)
    (hq:0<q) (hq1:q≤1) {k:ℕ} (hk:0<k) (hGroup:BlockRows s (q^k) (clippedSlackPower cut U k)) (n:ℕ) :
    BlockRows s (replacedCost s q k*q^n) (replacedSlackPower cut U k n) := by
  unfold replacedSlackPower
  have hPow := block_rows_pow hs (pow_nonneg hq.le _) hGroup (n/k)
  have hR := remainder_rows cut U (n%k) k hs (Nat.mod_lt _ hk).le
  have hB := block_rows_mul hs (remainderCost_nonneg _ _) hPow hR
  intro x
  apply (hB x).trans
  rw [←pow_mul]
  have h := div_power_bound hq hq1 hk n
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) (remainderCost_nonneg _ _)).trans
  unfold replacedCost
  ring_nf
  exact le_rfl

theorem replacedSlack_cols (cut:Paper.Lattice N) (U:GaugeField N) {s q:ℝ} (hs:0≤s)
    (hq:0<q) (hq1:q≤1) {k:ℕ} (hk:0<k) (hGroup:BlockCols s (q^k) (clippedSlackPower cut U k)) (n:ℕ) :
    BlockCols s (replacedCost s q k*q^n) (replacedSlackPower cut U k n) := by
  unfold replacedSlackPower
  have hpR := block_rows_pow hs (pow_nonneg hq.le _) (block_rows_star.mpr hGroup) (n/k)
  have hpC : BlockCols s (Real.sqrt 12*(q^k)^(n/k)) (clippedSlackPower cut U k^(n/k)) := by
    apply block_rows_star.mp
    simpa only [star_pow] using hpR
  have hR:=remainder_cols cut U (n%k) k hs (Nat.mod_lt _ hk).le
  have hB:=block_cols_mul hs (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (pow_nonneg hq.le _) _)) hpC hR
  intro x
  apply (hB x).trans
  rw [←pow_mul]
  have h:=div_power_bound hq hq1 hk n
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) (remainderCost_nonneg _ _)).trans
  unfold replacedCost
  ring_nf
  exact le_rfl

#print axioms choose_group_size
#print axioms chosen_group_contraction
#print axioms H_norm_unrestricted
#print axioms remainder_rows
#print axioms replacedSlackPower_closed_support_eq
#print axioms replacedSlack_rows
#print axioms replacedSlack_cols
end Step18Aux.LocalHeat.Radial
