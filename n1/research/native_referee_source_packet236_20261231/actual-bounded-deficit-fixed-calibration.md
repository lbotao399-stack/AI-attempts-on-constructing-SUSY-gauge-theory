# U05 bounded-deficit EnergyNonneg: one fixed panel suffices

Exact collaborator PR2368 head72195c641abde206da44eb2ec7a7024d05f6e26c, SlopeSelection/Seven.lean retains `sign : Energy.EnergyNonneg S` unchanged as seventh field. SlopeSelection/Sign.lean uses uniform sign at fixed deficit stop-loss, not global pointwise growth. This note replaces adaptive fine-cell EnergyGrowth by a simpler actual fixed-cell compactness proof, preserving the original arbitrary history quantifier and D01 actual sign-source obligations.

1. Fix T∈ℝ and ε_bad>0. Counterexamples to eventual EnergyNonneg select increasing i_j, δ_j in original interior, strict c_j, H_j≤T, r_j>0, e_j<−ε_bad, each with actual LimitsAt of the same original family. Original PartitionBound gives H_j≥−B via ChargeCalibration.deficit_floor, no separate assumption. Take fixed coarse observing cell ℓ≥a0 (a0 multiple; D01's actual ℓ=1/2 or larger 3^m/2) once for low calibration, using original (19)/(20) at level0. This avoids any ℓ→0, fine observed-level correction, or adaptive overhead. Common shifted deficit H*=M'+H/n0⁴≥0 for M'≥max(M,B/n0⁴,0). Uniform actual finite cutoff root weight upper W*=max(1, exp((2M'+T/n0⁴+1) Vcell)) (or increase by fixed finite tail slack). Since exact physical units weight=(exp((H*+M'+1)Vcell)), weight W_j≤W*. Fixed profile shapes and support geometry constants common across the whole compact original coupling family.

2. Literal PR2302 Cell.error(q,W)=ε(q)+C0 W/(L²)^q. Choose q* once so q*>s=0, all fixed supports within the chosen cell, ε(q*)≤threshold/2, and C0 W*/(L²)^q*≤threshold/2. Possible by ε(q)→0 and L>1; NO selection per history. Use actual selected level-q* Ward and seven panel rows from original common physical source, with exact Wick identities supplied by v3/v4. Actual scalar partition row and observation are same connected history, actual direct Vacuum(20) per-word bound, fixed calibration K and q* profiles. Physical mass row at level0 exactly m z with z≠0 (original choice time μ=3 gives z=−1). All selected cutoff refinements preserve prescribed D,r,e by strict composition. Do not require all q* after that, except ordinary finite column transport to q* which is already part of source.

3. Exact PR2302 Gain.calibrated_lower (uses Chain) and Panel.panel_error imply a_j≥a_min=lower(d.k,d.b)/(d.k.R^q*)^d.k.ν>0 for all j. The physical normalized current was fixed once per selected history, so this is the same a in its local contact/trace identity, not a fit. There is no positivity premise: in typed OriginalCellAt.algebra remove redundant `0<a`; original Ward action supplies real scalar, positivity follows here. The old code may obtain positive a independently, but no circular use is needed. MassTest actual fixed 16-term level0 row and observation bound yields |m_j|≤(d.C/‖d.z‖) W*=M_K. Original Realization.energy_eq then e_j=−m_j/a_j with this same pair and exact positive r. This can be derived using ContactLimit and actual trace recenter, retaining exact original e, not interpreted as OS shift.

4. New contradiction-only gain compactness: e_j<−ε_bad and a_j≥a_min imply m_j>ε_bad a_j≥ε_bad a_min>0. Since |m_j|≤M_K, also a_j<M_K/ε_bad. Thus a,m lie in fixed compact intervals even without **any** uniform upper gain or inverse spinor/curvature floor. A sequence with no counterexamples requires no extraction; if nonempty, M_K≥positive. Extract a_j→a'>0, m_j→m'>0, δ_j→δ* in common closed original interval, simultaneously with D01 original fixed-cell infinite-volume local words and actual RG/normalized row data. For each fixed q actual finite matrix+inverse entry bounds and actual h,S floors pass under the original compact family; no diagonal inverse from mere limit assumed. This is extra data for local-field realization but unnecessary for upper a compactness. Because m_j lower bound is uniform, m'≥ε_bad a_min>0 independently of convergence of energies e_j; no need show e'∈ℝ or e_j→−m'/a' for contradiction (although compact a>0 would allow it). Derived sign in actual limiting physical g current is m'≤0 from D01 final sign. Contradiction. No separate OS positive generator or vacuum energy assumption is needed if D01 midpoint-convex RP proof valid; audited narrow ACCEPT for A(r)+A(s)≥2A((r+s)/2), upper far bound ⇒ A'≤0.

5. Critical scope: original Step30(a) cutoff selection is not duplicated. The quantitative low panel/source registration and original all-history compact-family applicability remain actual analytic obligations. The old dense continuation can cover exceptional couplings only for scalar inequalities, not define Ward laws there; for bounded deficit one may instead use real analytic continuity of original F,FP,b' on composed cutoff and choose good nearby δ' with H≤T+1 and e<−ε_bad/2 at each counterexample. The pointwise bad δ may approach endpoints, but choose δ'_j inside exact good dense interval and |δ'_j−δ_j|→0. This preserves uniform T+1, ε_bad/2 and same given history after further strict selection. Thus no universal Word/Ward claim at exceptional δ needed. D01 handles actual word compactness and limiting sign, not this algebra/quantifier.

## Lean source candidate, minimal Mathlib-only compact contradiction inequality

This is a small exact native target when writable compiler returns; not replayed. It intentionally uses no abstract physical family and no hidden positiveness.

```lean
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Filter Topology Set
namespace ActualBoundedDeficitCalibration432

theorem bad_energy_bounds {a m e c M ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    (ha : c ≤ a) (hm : |m| ≤ M)
    (he : e = -m/a) (hbad : e < -ε) :
    c ≤ a ∧ a ≤ M/ε ∧ ε*c ≤ m ∧ m ≤ M := by
  have hap : 0 < a := hc.trans_le ha
  have hb : -m < -ε*a := (div_lt_iff₀ hap).mp (he ▸ hbad)
  have hmup := (le_abs_self m).trans hm
  have hl : ε*a < m := by linarith
  exact ⟨ha, (le_div_iff₀ hε).mpr (by linarith [hl]), 
    (mul_le_mul_of_nonneg_left ha hε.le).trans hl.le, hmup⟩

theorem positive_mass_limit {a m e : ℕ→ℝ} {c M ε m0 : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    (ha : ∀ j, c ≤ a j) (hm : ∀ j, |m j| ≤ M)
    (he : ∀ j, e j = -m j/a j) (hbad : ∀ j, e j < -ε)
    {u : ℕ→ℕ}
    (hlim : Tendsto (m ∘ u) atTop (𝓝 m0)) : 0 < m0 := by
  have h : ε*c ≤ m0 := le_of_tendsto hlim (Eventually.of_forall fun j =>
    (bad_energy_bounds hc hε (ha (u j)) (hm (u j)) (he (u j)) (hbad (u j))).2.2.1)
  exact (mul_pos hε hc).trans_le h

theorem bad_sequence_impossible {a m e : ℕ→ℝ} {c M ε m0 : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    (ha : ∀ j, c ≤ a j) (hm : ∀ j, |m j| ≤ M)
    (he : ∀ j, e j = -m j/a j) (hbad : ∀ j, e j < -ε)
    {u : ℕ→ℕ} (hlim : Tendsto (m ∘ u) atTop (𝓝 m0)) (hsign : m0 ≤ 0) : False :=
  (not_lt_of_ge hsign) (positive_mass_limit hc hε ha hm he hbad hlim)

end ActualBoundedDeficitCalibration432
#print axioms ActualBoundedDeficitCalibration432.bad_energy_bounds
#print axioms ActualBoundedDeficitCalibration432.positive_mass_limit
#print axioms ActualBoundedDeficitCalibration432.bad_sequence_impossible
```

Typed API likely fix required at he ▸ hbad: use explicit `have hb0 : -m/a < -ε := by simpa only [he] using hbad` then `div_lt_iff₀ hap`. Use exact `mul_comm a ε` when linarith doesn't align ε*a vs a*ε. No native compiler claim. Full actual annotation still requires original fixed-cell word supplier and original sign. D01 Independent reviewer requested. 

## Exact target type and extraction receiver (06:45)
Original source pinned by PR2368 base head72195c... at `n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean`: `def EnergyNonneg (S : Disk fam) : Prop := ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo fam.lo fam.hi, ∀ c, StrictMono c → ∀ H r e, LimitsAt S δ i c H r e → H ≤ K → -e ≤ ε`. Scope exact, no chosen common c restriction. The following typed receiver changes no quantifier and uses the same `extraction_of_frequently_atTop` as collaborator SlopeSelection/Further.lean. Raw source uncompiled, Mathlib API may need fixes. It proves original target from exact contradiction-sequence supplier, not a proof of the supplier.

```lean
import LatticeDag.Energy.Family
import ActualBoundedDeficitCalibration432

namespace ChargeCalibration
open LatticeGap LatticeDag.Energy Filter Topology Set
open ActualBoundedDeficitCalibration432
noncomputable section

structure ActualBadPeriod {fam : CouplingFamily} (S : Disk fam)
    (K ε : ℝ) (i : ℕ) where
  δ : ℝ
  c : ℕ→ℕ
  H r e : ℝ
  interior : δ∈Ioo fam.lo fam.hi
  mono : StrictMono c
  data : LimitsAt S δ i c H r e
  deficit : H≤K
  bad : e < -ε

/-- Exact failure of original eventual sign supplies arbitrarily
large bad periods, each retaining its actual coupling and cutoff. -/
theorem badPeriods {fam : CouplingFamily} (S : Disk fam) (K ε : ℝ)
    (h : ¬ (∀ᶠ i in atTop,∀ δ∈Ioo fam.lo fam.hi,∀ c,StrictMono c→
      ∀ H r e,LimitsAt S δ i c H r e→H≤K→-e≤ε)) :
    ∃ p : ℕ→ℕ, StrictMono p ∧ ∀ n,Nonempty (ActualBadPeriod S K ε (p n)) := by
  have hf : ∃ᶠ i in atTop,Nonempty (ActualBadPeriod S K ε i) := by
    intro hn
    apply h
    filter_upwards [hn] with i hi
    intro δ hδ c hc H r e hdata hH
    by_contra hb
    apply hi
    exact ⟨⟨δ,c,H,r,e,hδ,hc,hdata,hH,by linarith⟩⟩
  exact extraction_of_frequently_atTop hf

/-- Compactness receiver after actual fixed-cell and same-law sign.
For every hypothetical bad sequence, calibration supplies one
uniform positive lower a, bounded m, same original energy identity,
and an actual infinite-volume subsequence whose signed mass is ≤0. -/
def ActualBadLimitSource {fam : CouplingFamily} (S : Disk fam) : Prop :=
  ∀ K ε : ℝ,0<ε→∀ p : ℕ→ℕ,StrictMono p→
    ∀ w : ∀ n,ActualBadPeriod S K ε (p n),
    ∃ a m : ℕ→ℝ,∃ c M m0 : ℝ, 0<c ∧
      (∀ j,c≤a j) ∧ (∀ j,|m j|≤M) ∧
      (∀ j,(w j).e = -m j/a j) ∧
      ∃ u : ℕ→ℕ,StrictMono u ∧ Tendsto (m∘u) atTop (𝓝 m0) ∧ m0≤0

theorem actualEnergyNonneg_from_badLimitSource {fam : CouplingFamily}
    {S : Disk fam} (source : ActualBadLimitSource S) : EnergyNonneg S := by
  intro K ε hε
  by_contra h
  obtain ⟨p,hp,hbad⟩:=badPeriods S K ε h
  let w : ∀ n,ActualBadPeriod S K ε (p n) := fun n=>Classical.choice (hbad n)
  obtain ⟨a,m,c,M,m0,hc,ha,hm,he,u,hu,hlim,hsign⟩:=source K ε hε p hp w
  exact bad_sequence_impossible hc hε ha hm he (fun j=>(w j).bad) hlim hsign

end
end ChargeCalibration

#print axioms ChargeCalibration.badPeriods
#print axioms ChargeCalibration.actualEnergyNonneg_from_badLimitSource
```
The actual supplier is exactly §§1–5 (one fixed q*, mass projection, trace identity, varying-history compactness, D01 sign). This native receiver's only goal is to preserve the exact original quantified type. It does not award credit by itself.

## Fixed-panel native bridge (no all-q experiment for bounded sign)
Exact existing PR2302 Cell.select_level and Gain.calibrated_lower already do scale choice and actual physical floor. For a bad K-family, W* fixed before any history. With `Ready d q0`, choose q by `select_level hq0 hW`, then any actual fixed-panel witness at that q produces uniform lower positive and mass bound. This deliberately does not require `SmallCells` or a complete `Experiment`. Further native source, no replay:

```lean
import ChargeCalibration.FiniteScale
import ChargeCalibration.Enlarge

namespace ChargeCalibration
noncomputable section

structure BoundedFixedPanel (d : Cell) (q : ℕ) (W a m : ℝ) where
  chain : Chain d.k
  raw : Readings
  ward : Ward (chain.frame q) raw (chain.dir q) a
  words : Panel (chain.frame q) raw d.b d.k.L q W d.C₀ (d.ε q)
  mass : MassTest d.z d.C W m

theorem fixed_panel_lower_mass {d : Cell} {q : ℕ} {W Wstar a m : ℝ}
    (P : BoundedFixedPanel d q W a m)
    (hW : 0 < W) (hWstar : W ≤ Wstar)
    (he : error d Wstar q ≤ threshold d.b) :
    lower d.k d.b/(d.k.R^q)^d.k.ν ≤ a ∧
      |m| ≤ (d.C/‖d.z‖)*Wstar := by
  have hp := enlarge_panel P.words hW hWstar
  have hw : 0≤Wstar := hW.le.trans hWstar
  have hc := panel_error hp (ratio_pos d.k) hw
  have hmass := mass_bound d.hz hW.le P.mass
  refine ⟨calibrated_lower P.chain q P.ward hc he,hmass.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hWstar (div_nonneg d.hC (norm_nonneg d.z))

theorem choose_fixed_panel_level (d : Cell) (Wstar : ℝ) (hWstar : 1≤Wstar) :
    ∃ q > d.s,∃ a_min > 0,
      ∀ W a m,0<W→W≤Wstar→BoundedFixedPanel d q W a m→
        a_min≤a ∧ |m|≤(d.C/‖d.z‖)*Wstar := by
  obtain ⟨q0,hq0⟩:=cutoff_exists d
  obtain ⟨q,hq,he,_⟩:=select_level hq0 hWstar
  let a_min := lower d.k d.b/(d.k.R^q)^d.k.ν
  have hap : 0<a_min := div_pos (lower_pos d.k d.b)
    (Real.rpow_pos_of_pos (pow_pos (zero_lt_one.trans (base_gt d.k)) q) _)
  exact ⟨q,hq0.1.trans_le hq,a_min,hap,fun W a m hW hl P=>
    fixed_panel_lower_mass P hW hl he⟩

end
end ChargeCalibration
#print axioms ChargeCalibration.fixed_panel_lower_mass
#print axioms ChargeCalibration.choose_fixed_panel_level
```
The two named physical supplies now separate cleanly: actual q* 7 rows (v4 free kernel, original fixed-cell (20), same selected Ward) and actual local mass row (19), while full original energy equation comes from Realization at same a,m. If the physical family only gives estimates on dense good E, §5 transfers the bad sequence first with T+1 and ε_bad/2 and never manufactures Ward at exceptional coupling. `error` def and `Costs.R=L²` are literal existing collaborator, possibly need `simpa [error,Costs.R]` in hc/he coercion. No score change.

## Stronger finite transport simplification and peer acceptance
D01 independent NARROW ACCEPT §§1–5 including Montel detail and exact bad-period quantifier. Correct reading of §5: extract F,FP,**b'** and needed F',FP', not divergent b, on same arbitrary c. Exact positive F,FP at δ and positive bare speed yield continuous H,e nearby. Choose good δ'_j for that same extraction with H'≤T+1, e'<−ε_bad/2 and |δ'_j−δ_j|→0. All actual original family conditions retained. This is useful even if original physical Ward estimates only proved on good dense couplings; no fake exceptional Ward.

Further simplify the lower calibration: `Chain` is unnecessary. At one fixed q* only finite steps 0,…,q*−1 occur. Same original fixed q uniform step norm² ≤D_j (D_j≥1); let D=max_j D_j or 1+ΣD_j. Literal one_step yields s_i=Λ_i²/r_i≤D s_{i+1}. Thus exact s_q≥c_init/D^q from actual initial unit normalized current c_init>0. Fixed q spin/curv upper product S_q² h_q²≤C_spin from original fixed-level positive families. Then gain_q=s_q/(S_q²h_q²)≥c_init/(D^q C_spin). Existing `calibrate` supplies a≥b.c gain_q/4, giving a_min>0. No all-q Chain or asymptotic spin cost, no early/late selection. Uniform q→∞ free comparison still needed to choose q first under bounded W, but unrelated to transport floor once chosen. Existing `Cell` may still be used merely as fixed choice of error ε(q)+C0 W*/L^{2q}; only L>1, ε→0, C0≥0 needed. Native exact small finite transport candidate (source only):

```lean
import ChargeCalibration.Gain

namespace ChargeCalibration
noncomputable section

theorem fixed_prefix_size_bound (s : ℕ→ℝ) (q : ℕ) (D c : ℝ)
    (hD : 1≤D) (hc : c≤s 0) (hs : ∀ i,s i≥0)
    (step : ∀ i<q,s i≤D*s(i+1)) : c≤D^q*s q := by
  have hi : ∀ k≤q,c≤D^k*s k := by
    intro k hk
    induction k with
    | zero => simpa using hc
    | succ k ih =>
      have hk' : k<q := by omega
      calc
        c ≤ D^k*s k := ih hk'.le
        _ ≤ D^k*(D*s(k+1)) := mul_le_mul_of_nonneg_left (step k hk') (by positivity)
        _ = D^(k+1)*s(k+1) := by rw [pow_succ]; ring
  exact hi q le_rfl

theorem fixed_gain_floor (p : Frame) (D c C : ℝ) (q : ℕ)
    (hD : 1≤D) (hc : 0<c) (hC : 0<C)
    (hs : c≤D^q*size p) (hspin : p.S^2*p.h^2≤C) :
    c/(D^q*C)≤gain p := by
  have hg := gain_pos p
  rw [div_le_iff₀ (by positivity)]
  rw [size_gain] at hs
  exact hs.trans (by
    calc D^q*(gain p*(p.S^2*p.h^2)) ≤ D^q*(gain p*C) :=
       mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hspin hg.le) (by positivity)
     _ = gain p*(D^q*C) := by ring)

theorem actual_finite_transport_lower (p : ℕ→Frame) (u : ℕ→Direction)
    (B : ℕ→Transfer) (L D c C : ℝ) (q : ℕ)
    (hL : 0<L) (hD : 1≤D) (hc : 0<c) (hC : 0<C)
    (start : c≤size (p 0)) (early : ∀ i<q,‖B i‖^2≤D)
    (spacing : ∀ i<q,(p i).r=L*(p(i+1)).r)
    (transport : ∀ i<q,column (p i) (u i)=Real.sqrt L • B i (column (p(i+1)) (u(i+1))))
    (spin : (p q).S^2*(p q).h^2≤C)
    (v : Readings) (b : Free) (a err : ℝ)
    (wd : Ward (p q) v (u q) a)
    (comp : Compared (rescale (p q) v) (freeValues b) err)
    (close : err≤threshold b) : b.c*c/(4*D^q*C)≤a := by
  have hstep (i : ℕ) (hi : i<q) : size (p i)≤D*size (p(i+1)) :=
    (one_step hL (spacing i hi) (transport i hi)).trans
      (mul_le_mul_of_nonneg_right (early i hi) (size_pos _).le)
  have hs := fixed_prefix_size_bound (fun i=>size (p i)) q D c hD start
     (fun i=>(size_pos _).le) hstep
  have hg := fixed_gain_floor (p q) D c C q hD hc hC hs spin
  apply le_trans _ (calibrate wd comp close).2.2.2
  calc
    _ = b.c*(c/(D^q*C))/4 := by noncomm_ring
    _ ≤ b.c*gain (p q)/4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg b.hc.le) (by norm_num)

end
end ChargeCalibration
#print axioms ChargeCalibration.fixed_prefix_size_bound
#print axioms ChargeCalibration.fixed_gain_floor
#print axioms ChargeCalibration.actual_finite_transport_lower
```
Potential source syntax fixes: function application use spaces `s (i+1)`, `p (i+1)`; identity with real division needs `ring` or `field_simp [pow_ne_zero q ...]` instead of `noncomm_ring`. The actual positive denominator is already given. The only recurrence required on i<q, so this is strictly weaker than full Chain. Root notified. 

## Original source pin check
Re-read exact original Vacuum zero blob d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a §6 Lemma6(b), (19),(20),(21), Lemma7 (22), from PR2368 commit. Text explicitly chooses ℓ=1/2·3^{−mbar}, mbar=0 allowed, and a0=1/(32·3^{j0}), so ℓ/a0=16·3^{j0}; d/ℓ even for all i. For ℓ multiple of a0 (19) directly from Volume(4)-(7) and Products Thm3/4 at level0; no fine correction (19a). (20) source explicitly says comparison with free ε(q)+C_{ℓ,p} L^{−2q} exp{} with ε(q)→0 independent i,l,δ. (21) gives lower physical a precisely c0/2 times s_q. Lemma7 invokes uniform boundedness of couplings/waves at each fixed level, same ω' and convergent coefficient vectors, and notes no common x_* across periods used. Our bounded fixed-q* proof eliminates even the least-level adaptive q overhead assertion and the claim upper a independently of bad sign. Original direct source pin matches exact narrowed assumptions.
