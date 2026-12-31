import PairedWords.TwoLimits
import PairedWords.Cone
import PairedWords.CentreLimit
import LatticeDag.Energy.Family

/-! Original fixed-cell bounded-deficit comparison must live
along the supplied arbitrary strict cutoff subsequence. It does
not assume a vacuum lower bound at discarded cutoffs. This
source uses the literal rawMatrix/shiftMatrix and denominatorA
of the original PairedWords packet; no alternate heat partition. -/
noncomputable section
namespace PairedWords
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
open scoped BigOperators ComplexConjugate
open TwistedVacuum
variable {tr:Trajectory}{k:ℕ}

/-- Exact preexisting retained two errors, on the actual c j
rather than a fake renumbered microscopic cutoff j. -/
def OriginalRetainedAlong (D:Notes tr)(i:ℕ)(μ:Fin 4)
    (W:Fin k→Word)(c:ℕ→ℕ):Prop:=
  ∃ τ:ℕ→ℝ,Tendsto τ atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, ∃ M:ℝ,0≤M ∧
      ∀ᶠ j in atTop,Nonempty (Retained D i (c j) μ W t M (τ t))

/-- The literal FixedEstimates producer at each true cutoff c j,
with fixed observing t and its own M. The actual owner/marked
producer remains the same required field; no independent law. -/
def OriginalFixedEstimatesAlong (D:Notes tr)(i:ℕ)(μ:Fin 4)
    (W:Fin k→Word)(c:ℕ→ℕ):Prop:=
  ∃ (d:ℕ)(B:ℝ)(Q:ℕ→ℝ),1≤B ∧ Tendsto Q atTop atTop ∧
    ∀ᶠ t in atTop,∃ (M:ℝ)(e:ℕ→ℕ→ℝ),1≤M ∧ Feedback e ∧
      ∀ᶠ j in atTop,Nonempty (FixedEstimates D i (c j) μ W t d B M (tailRate Q t) e)

theorem originalFixedEstimatesAlong_retained {D:Notes tr}{i:ℕ}{μ:Fin 4}
    {W:Fin k→Word}{c:ℕ→ℕ}(hc:StrictMono c)
    (h:OriginalFixedEstimatesAlong D i μ W c):
    OriginalRetainedAlong D i μ W c:=by
  obtain ⟨d,B,Q,hb,hq,ht⟩:=h
  have hs: Tendsto (fun t=>startBound B d*tailRate Q t) atTop (𝓝 0):=by
    simpa using (tail_limit hq).const_mul (startBound B d)
  refine ⟨_,hs,?_⟩
  filter_upwards [ht,hq.eventually (eventually_ge_atTop 0)] with t ht' hq'
  obtain ⟨M,e,hm,hf,hn⟩:=ht'
  refine ⟨M^2,sq_nonneg _,?_⟩
  filter_upwards [hn,hc.tendsto_atTop.eventually (eventually_ge_atTop t)] with j hj htc
  obtain ⟨F⟩:=hj
  exact F.transfer hb hm hf htc (Real.rpow_nonneg hq' _)

theorem originalRetainedAlong_close {D:Notes tr}{i:ℕ}{μ:Fin 4}
    {W:Fin k→Word}{c:ℕ→ℕ}(hc:StrictMono c)
    (h:OriginalRetainedAlong D i μ W c){ε:ℝ}(he:0<ε):
    ∀ᶠ j in atTop,∃ P:Plane tr i (c j) μ k,Gram P.matrix ∧
      ∀ x y,‖shiftMatrix D i (c j) μ W x y-P.matrix x y‖≤ε:=by
  obtain ⟨τ,hτ,ht⟩:=h
  obtain ⟨t,⟨M,hM,hM'⟩,hτ'⟩:=
    (ht.and (hτ.eventually (gt_mem_nhds (half_pos he)))).exists
  have hm:Tendsto (fun j=>majorant M*allowance t (c j)) atTop (𝓝 0):=by
    simpa using ((allowance_limit t).comp hc.tendsto_atTop).const_mul (majorant M)
  filter_upwards [hM',hc.tendsto_atTop.eventually (boxes tr i),
    hm.eventually (gt_mem_nhds (half_pos he))] with j hR hn hsmall
  obtain ⟨a⟩:=hR
  refine ⟨a.P,a.P.gram hn,fun x y=>(compare_raw a.P (a.entry hM x y)).trans ?_⟩
  change τ t<ε/2 at hτ'
  change majorant M*allowance t (c j)<ε/2 at hsmall
  linarith

/-- Limit of the literal old link-plane reflected matrix,
along the actual cutoff subsequence at this fixed physical period.
The finite raw covariance is not declared positive. -/
theorem originalRetainedAlong_gramLimit {D:Notes tr}{i:ℕ}{μ:Fin 4}
    {W:Fin k→Word}{c:ℕ→ℕ}(hc:StrictMono c)
    (h:OriginalRetainedAlong D i μ W c)(L:Fin k→Fin k→ℂ)
    (hlim:∀ x y,Tendsto (fun j=>shiftMatrix D i (c j) μ W x y)
      atTop (𝓝 (L x y))):Gram L:=by
  intro a
  have hl:=quadratic_limit hlim a
  have hnear:∀ ε:ℝ,0<ε→∀ᶠ j in atTop,∃ t:ℝ,0≤t ∧
      ‖quadratic a (shiftMatrix D i (c j) μ W)-t‖≤ε:=by
    intro ε hε
    have hp:0<price a+1:=by linarith [price_nonneg a]
    have h' := originalRetainedAlong_close hc h (div_pos hε hp)
    filter_upwards [h'] with j hj
    obtain ⟨P,hP,hE⟩:=hj
    obtain ⟨t,ht,hcost⟩:=near_gram a hE hP
    refine ⟨t,ht,hcost.trans ?_⟩
    calc
      _≤(price a+1)*(ε/(price a+1)):=by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _=ε:=by field_simp [hp.ne']
  obtain ⟨t,ht,heq⟩:=real_limit hl hnear
  exact ⟨t,ht,heq⟩

/-- LimitsAt supplies a same-physical-vacuum floor along its OWN
strict extraction. Conversion from actual u0=S.w to an observing
u_t is a single scalar ratio bounded by the actual fixed-t
extraction ledger; no second normalization or heat denominator. -/
theorem originalLimitsAt_retainedVacuumFloor
    {fam:LatticeGap.CouplingFamily}(S:LatticeDag.Energy.Disk fam)
    {δ:ℝ}{i:ℕ}{c:ℕ→ℕ}{H r e:ℝ}
    (h:LatticeDag.Energy.LimitsAt S δ i c H r e)
    (u:ℕ→ℝ)(C:ℝ)
    (hcomp:∀ᶠ j in atTop,u (c j)-S.w δ i (c j)≤C):
    ∃ M:ℝ,1≤M ∧ ∀ᶠ j in atTop,
      1≤M*(Real.exp (-u (c j))*‖denominatorA (fam.tr δ) i (c j)‖):=by
  let y:=Real.exp (-(S.L i^4*H))
  have hy:0<y:=Real.exp_pos _
  have hf:∀ᶠ j in atTop,y/2< Real.exp (-S.w δ i (c j))*
      LatticeDag.Energy.ZA fam δ i (c j):=
    h.vacuum.eventually (lt_mem_nhds (by linarith))
  let M:=max 1 (2*Real.exp C/y)
  refine ⟨M,le_max_left _ _,?_⟩
  filter_upwards [hf,hcomp] with j hj hC
  have hZ:LatticeDag.Energy.ZA fam δ i (c j)=
      ‖denominatorA (fam.tr δ) i (c j)‖:=rfl
  rw [hZ] at hj
  have hscalar:Real.exp (-C)*Real.exp (-S.w δ i (c j))≤
      Real.exp (-u (c j)):=by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hb:Real.exp (-C)*(y/2)≤Real.exp (-u (c j))*
      ‖denominatorA (fam.tr δ) i (c j)‖:=
    (mul_le_mul_of_nonneg_left hj.le (Real.exp_nonneg _)).trans
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hscalar (norm_nonneg _))
  calc
    1=(2*Real.exp C/y)*(Real.exp (-C)*(y/2)):=by
      rw [Real.exp_neg]
      field_simp [hy.ne',(Real.exp_pos C).ne']
    _≤M*(Real.exp (-u (c j))*‖denominatorA (fam.tr δ) i (c j)‖):=
      mul_le_mul (le_max_right _ _) hb (by positivity) (by positivity)

end PairedWords
#print axioms PairedWords.originalRetainedAlong_gramLimit
#print axioms PairedWords.originalLimitsAt_retainedVacuumFloor
