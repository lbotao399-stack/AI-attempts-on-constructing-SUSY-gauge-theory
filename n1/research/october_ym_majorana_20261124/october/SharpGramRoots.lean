-- SPDX-License-Identifier: Apache-2.0
import YM.SharpGram.InContext

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace OctoberRecovery.Sharp
open YM Function Set Filter Lattice RG Wilson Extraction Spec Org MergeProof
open Source Extra.Histories Next.UVStress OPE OPE.Log SharpGram SharpGram.Weak
open scoped Topology BigOperators ContDiff

variable {G : Gauge} {C : Family G} {f : Extraction.Order} {S : Table C.book}
variable (U : Spec.Final C f S) {W r D} (T : TableTickets C W r D) {d : ℕ}
variable (hG : G.Simple) {φ : Filter (ℕ × ℕ)} (hf : φ ≤ f.fuse)

include hG in
/-- At weights at most three the original, unprojected input itself is a
multiple of the normalized physical unit. -/
private theorem low_raw_unit (x : C.label d) (hd : d ≤ 3) :
    ∃ t : ℂ, x = t • C.refUnit d := by
  let F := C.labels.level d
  let c := (C.S.a (C.ref d) : ℂ)^d
  have hn : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (C.S.a_pos (C.ref d)).ne')
  have expanded := Size.core_plus F x
  rw [beforeFirst F hG x hd, zero_add] at expanded
  refine ⟨x 0 / c, ?_⟩
  change x = (x 0 / c) • (c • F.e0)
  rw [← mul_smul, div_mul_cancel₀ _ hn]
  exact expanded.symm

include U hG hf in
/-- The witness for the inlet cost uses exponent one and the constant lift
with the given raw coordinates. -/
theorem inlet_fixed (x : C.label d) (hd : d ≤ 3) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ i in φ,
      quota C d k i.1 i.2 x ≤ C.path.levels.clock.hatBeta k := by
  obtain ⟨t,ht⟩ := low_raw_unit hG x hd
  filter_upwards [eventually_ge_atTop (C.ref d),
    (Next.Rank.Station.hat_rate C.path.levels hG).eventually_ge_atTop ‖t‖,
    C.S.shrinks.eventually (ge_mem_nhds zero_lt_one)] with k hk hb ha
  filter_upwards [((Push.RelayDifference.cutoff_grows f).mono_left hf).eventually_ge_atTop k] with i hi
  rw [ht, quota_smul U.room.cutoff t (C.refUnit d) hk hi, quota_unit U.room.cutoff hk hi]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (C.S.a_pos k).le ha)).trans hb

include U hG hf in
/-- For positive input degree through three, even exponent zero suffices. -/
theorem inlet_zero_power (x : C.label d) (hpos : 0 < d) (hd : d ≤ 3) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ i in φ, quota C d k i.1 i.2 x ≤ 1 := by
  obtain ⟨t,ht⟩ := low_raw_unit hG x hd
  have vanishes : Tendsto (fun k => ‖t‖ * C.S.a k ^ d) atTop (𝓝 0) := by
    simpa only [zero_pow hpos.ne',mul_zero] using (C.S.shrinks.pow d).const_mul ‖t‖
  filter_upwards [eventually_ge_atTop (C.ref d),vanishes.eventually (ge_mem_nhds zero_lt_one)]
    with k hk small
  filter_upwards [((Push.RelayDifference.cutoff_grows f).mono_left hf).eventually_ge_atTop k] with i hi
  rw [ht,quota_smul U.room.cutoff t (C.refUnit d) hk hi,quota_unit U.room.cutoff hk hi]
  exact small

include U hG hf in
theorem inlet (x : C.label d) (hd : d ≤ 3) : Supplies C φ d (S.project d x) := by
  refine ⟨1,?_⟩
  filter_upwards [inlet_fixed U hG hf x hd] with k hk
  exact ⟨x,fun _ => x,rfl,tendsto_const_nhds,by simpa only [pow_one] using hk⟩

include U T hG in
/-- A unit-annihilating observer on the physical quotient sees only the raw core. -/
private theorem core_observer (L : S.Field d →ₗ[ℂ] ℂ) (unit : L (S.unit d) = 0)
    (x : C.label d) {k N p : ℕ} (hr : C.ref d ≤ k) (hk : k ≤ N) :
    let M := LinearMap.toContinuousLinearMap (L.comp (S.project d))
    ‖L (S.project d x)‖ ≤ ‖M‖ *
      ((C.S.a (C.ref d) / C.S.a k)^(d-3) * coreQuota C d k N p x) := by
  intro M
  let F := C.labels.level d
  have hz : M F.e0 = 0 := by
    have nonzero : (C.S.a (C.ref d) : ℂ)^d ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (C.S.a_pos (C.ref d)).ne')
    apply (mul_eq_zero.mp ?_).resolve_left nonzero
    change (C.S.a (C.ref d) : ℂ)^d • M F.e0 = 0
    rw [← map_smul]
    exact unit
  have raw := congrArg M (Size.core_plus F x)
  rw [map_add,map_smul,hz,smul_zero,add_zero] at raw
  change ‖M x‖ ≤ _
  rw [← raw]
  exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (referenceCore T U.room.cutoff hG x hr hk) (norm_nonneg _))

include U T hG hf in
theorem outlet {w : ℕ} (L : S.Field d →ₗ[ℂ] ℂ) (hw : w ≤ d) (he : w ≤ 3)
    (hp : Kills (C:=C) U.sector.derivatives hw L) : Releases C φ d w L := by
  let M := LinearMap.toContinuousLinearMap (L.comp (S.project d))
  let j := if w=0 then d else d-3
  let a := C.S.a (C.ref d)
  have ha : 0 < a := C.S.a_pos _
  have kills_unit (hwpos : 0 < w) : L (S.unit d)=0 := by
    rw [← U.sector.derivatives.fixs U.phase.transport.injection U.room.kernel.laws (Nat.zero_le d)]
    exact hp 0 hwpos _
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop (C.ref d),
    (Next.Rank.Station.hat_rate C.path.levels hG).eventually_ge_atTop (‖M‖ * a^j),
    C.S.shrinks.eventually (ge_mem_nhds zero_lt_one)] with k hk hpaid haSmall u _ hu q x z hq hlim
  let l := C.S.a k
  have hl : 0 < l := C.S.a_pos _
  have hzp : 0 ≤ z := by obtain ⟨i, hi⟩ := hq.exists; exact (quota_nonneg ..).trans hi
  apply le_trans (b := ‖M‖ * ((a/l)^j * z))
  · change ‖M x‖ ≤ _
    apply le_of_tendsto ((M.continuous.continuousAt.tendsto.comp hlim).norm)
    filter_upwards [hq,((Push.RelayDifference.cutoff_grows f).mono_left (hu.trans hf)).eventually_ge_atTop k]
      with i hquota hN
    by_cases hz : w=0
    · have hx := reference (p:=i.2) T U.room.cutoff (q i) hk hN
      exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx.trans (by
        unfold j; rw [if_pos hz]
        exact mul_le_mul_of_nonneg_left hquota (by change 0 ≤ (a/l)^_; positivity))) (norm_nonneg _))
    · have hx := core_observer U T hG L (kills_unit (Nat.pos_of_ne_zero hz)) (q i) hk (p:=i.2) hN
      rw [show j = d-3 from if_neg hz]
      exact hx.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((coreQuota_le _).trans hquota) (pow_pos (div_pos ha hl) _).le) (norm_nonneg _))
  rw [← mul_assoc,div_pow,← mul_div_assoc,pow_one]
  apply mul_le_mul_of_nonneg_right _ hzp
  apply le_trans (div_le_div_of_nonneg_right hpaid (pow_pos hl j).le)
  apply div_le_div_of_nonneg_left (zero_le_one.trans (C.path.levels.fits.delayed k).le) (pow_pos hl _)
  apply pow_le_pow_of_le_one hl.le haSmall
  by_cases h0 : w=0
  · simp [j,h0]
  dsimp only [j]; rw [if_neg h0]; omega

/-- The fitted Gram form is real on the free comparison space. Tuning the
complex field equivalences and transporting that form are separate operations. -/
theorem portfolio_prices {s : Filter (ℕ×ℕ)} [s.NeBot] (hs : s ≤ f.fuse)
    (fac : Facilities C f S) (D : ℕ) (X : Portfolio C U.room.cutoff D s) :
    ∃ Y : ℕ → ∀ d : ℕ, YM.Spin.change S d, PricedIn U X Y ∧
      ∀ d : Fin (D+1), Tendsto (fun k => Portfolio.inBasis U X k d (Y k d))
        atTop (𝓝 (Portfolio.model C d)) := by
  obtain ⟨_,_,_,prices⟩ := fac.costlier
  let tickets := prices.toTableTickets
  obtain ⟨Y,graded,relative⟩ := X.tune_grades U tickets hs fac.simpleGate
  have convergence (d : Fin (D+1)) := X.aligned U tickets hs fac.simpleGate d (he:=relative d)
  have meter : BasisMeter U X Y := by
    refine ⟨graded,fun d => ?_⟩
    obtain ⟨δ,hd,hfree⟩ := Portfolio.freely (C:=C) d
    let K := Portfolio.model C d
    refine ⟨δ/2,δ/2+‖K‖,half_pos hd,by positivity,?_⟩
    filter_upwards [SharpGram.stayNear (convergence d) (half_pos hd)] with k hk
    exact ⟨Portfolio.normBy hk,absorb K _ δ (δ/2) hfree (by simpa only [sub_half] using hk)⟩
  refine ⟨Y,⟨meter,?_,?_⟩,convergence⟩
  · intro d
    obtain ⟨δ,K,hd,hK,hbounds⟩ := meter.price d
    obtain ⟨p,entries⟩ := X.entryUse U tickets hs fac.simpleGate d K hK
    exact ⟨p,(entries.and hbounds).mono fun k hk => hk.1 (Y k d) hk.2.1⟩
  · intro d
    obtain ⟨δ,K,hd,hK,hbounds⟩ := meter.price d
    have departures := X.departUse U tickets hs fac.simpleGate d δ hd
    exact ⟨_,mul_nonneg (Real.sqrt_nonneg _) zero_le_two,
      (departures.and hbounds).mono fun k hk => hk.1 (Y k d) hk.2.2⟩

/-- Supply and price every available portfolio at every horizon on a given
    table, with the ultrafilter chosen after the table. -/
theorem for_table (fac : Facilities C f S) (coverage : Dense.Coverage C U.room.cutoff)
    (u : Ultrafilter (ℕ×ℕ)) (hu : (u : Filter _) ≤ f.fuse) (D : ℕ) :
    Nonempty (Weak.Portfolio C U.room.cutoff D u) ∧
    ∀ X : Weak.Portfolio C U.room.cutoff D u,
      ∃ Y : ℕ → ∀ d : ℕ, YM.Spin.change S d, PricedIn U X Y ∧
      ∀ d : Fin (D+1), Tendsto (fun k => Weak.Portfolio.inBasis U X k d (Y k d)) atTop
        (𝓝 (Weak.Portfolio.model C d)) := by
  obtain ⟨X,_⟩ := smearsFromCoverage (D:=D) coverage u hu
  exact ⟨⟨X⟩,fun X => portfolio_prices U hu fac D X⟩

theorem habitat (hG : G.Simple) {b : ℝ} (hb : 0<b) (f : Extraction.Order) :
    ∃ (C : Family G) (g : Extraction.Order) (T : Table C.book)
      (F : Spec.Final C (f.refine g) T) (L : EveryPhase.Almanac F)
      (P : Prescription F.sector.derivatives),
      C.Makes ∧ Spec.Calibrated C ∧
      C.path.levels.clock.kernel.penalty = b ∧
      UVExtension.Oasis.Floral (hG := hG) C ∧
      (Extraction.Order.mk Extraction.Sequence.full (f.refine g).per).Ordered C T ∧
      (∀ d k : ℕ, ∀ᶠ n in atTop,
        ∀ (r : ℕ) (v : Fin r → C.book.Token), (∀ i, (v i).1 ≤ d) →
          ∃ g, UVExtension.Poppy.Margins C r n k v g) ∧
      Facilities C (f.refine g) T ∧
      (∃ W r D, LogPackage C W r D ∧ TrueSteps C W) ∧
      EveryPhase.Completed F L ∧ AllShapes F P ∧
      Dense.Coverage C F.room.cutoff ∧
      -- all announced horizons, all sublimit choices in coverage on an arbitrary ultra
      (∀ U : Ultrafilter (ℕ×ℕ), (U : Filter _) ≤ (f.refine g).fuse → ∀ D : ℕ,
        Nonempty (Weak.Portfolio C F.room.cutoff D U) ∧
        ∀ X : Weak.Portfolio C F.room.cutoff D U,
          ∃ Y : ℕ → ∀ d : ℕ, YM.Spin.change T d,
          PricedIn F X Y ∧
          ∀ d : Fin (D+1), Tendsto (fun k => Weak.Portfolio.inBasis F X k d (Y k d)) atTop
                    (𝓝 (Weak.Portfolio.model C d))) := by
  obtain ⟨C,penalty,cal,makes,_,floral,pre,logPack,coverage,weak,extract⟩ :=
    YM.PhysicalNext.Repeat.Legato.uv_log hG hb
  obtain ⟨g,A,L,R,T,E,hA,s,_⟩ := extract f
  obtain ⟨hs,hE⟩ := weak (f.refine g) s.copies
  obtain ⟨M,I,hI,p⟩ := Acme.emanate (W:=E) pre hG hs hE s hA.clean.ready hA.clean.tilt
  obtain ⟨F⟩ := Acme.glistens cal hA.clean.ready hA.clean.tilt p
  obtain ⟨w,r,D,priced,trueSteps⟩ := logPack
  have fac : Facilities C (f.refine g) T :=
    ⟨⟨hs,hG,⟨w,r,D,priced.toPackage⟩,A,L,R,E,hA⟩,w,r,D,priced⟩
  obtain ⟨phases,complete⟩ := EveryPhase.all_characters F
  obtain ⟨P,hP⟩ := Prescription.chosen F.room.kernel.laws.toSymmetric F.phase.transport.injection
  obtain ⟨_,hc⟩ := coverage
  refine ⟨C,g,T,F,phases,P,makes,cal,penalty,floral,UVExtension.Reports.useFull floral ⟨F⟩,
    UVExtension.Poppy.bravo (UVExtension.Oasis.appears floral),fac,⟨w,r,D,priced,trueSteps⟩,
    complete,fac.toServices.everything F P hP,hc,?_⟩
  exact for_table F fac hc

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.inlet_zero_power
#print axioms OctoberRecovery.Sharp.inlet_fixed
#print axioms OctoberRecovery.Sharp.inlet
#print axioms OctoberRecovery.Sharp.outlet
#print axioms OctoberRecovery.Sharp.for_table
#print axioms OctoberRecovery.Sharp.habitat
