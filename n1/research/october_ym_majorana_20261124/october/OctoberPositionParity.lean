-- SPDX-License-Identifier: Apache-2.0
import OctoberRefinement
import OctoberSelection
import YM.Pert.Parity.End
import Lean

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace OctoberRecovery
open YM YM.Pert YM.Pert.Position YM.Pert.Parity YM.Maxwell YM.Lattice YM.Climb YM.Spec
open YM.Labels YM.Pert.RawLabels YM.PhysicalNext.Repeat.Legato YM.MergeProof
open Set Filter Function
open scoped Topology Classical

/-- Each row and basis tuple is the smeared zeroth coefficient of the fixed
regulator. The clean test supplies compact support away from coincidence. -/
theorem finite_leading {G : Gauge} {d t : ℕ} {A : Labels.Frames G} (Q : Conditions A d t)
    (H : CleanProfiles Q) (L : Side) (hL : 1 < L.val) :
    Tendsto (fun m : ℕ => finite Q L m 0) atTop (𝓝 (white Q)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro z
  obtain ⟨f,hf⟩ := H i
  simpa only [finite,white,← hf] using
    Rig.zerothProfile d A L hL (fun k => baring A d (z k)) f f.continuous f.hasCompactSupport f.tsupport_subset

/-- In degrees through five coat fixes every physical label. The coefficient
of the same multilinear form at an odd regulator order changes sign. -/
theorem low_read {G : Gauge} {d : ℕ} {F : Frames G} (hg : G.Simple) (hd : d ≤ 5) {σ : ℕ}
    (X : Conditions F d σ) (L : Side) (m j : ℕ) (h : Odd j) :
    finite X L m j = (0 : Ledger X) := by
  have fixes : pull X (finite X L m j) = finite X L m j := by
    funext i z
    let u := fun k => baring F d (z k)
    change decode X (finite X L m j) (fun k => Coat F d (u k)) = _
    simp only [Coat_even F hg hd]
    exact decode_map X i ((PowerSeries.coeff j).compMultilinearMap
      (Full.profile d (X.arity i) F L m (X.profiles i))) (finite X L m j) (fun _ => rfl) u
  rw [pull_finite,Odd.neg_one_pow h] at fixes
  exact minus_id_forces fixes

/-- Recover the raw comparison and board for any supplied first extension.
The derivative order in the unconditioned comparison is zero. -/
private theorem recovered_crest {G : Gauge} {C : Family G} {f : Extraction.Order}
    {S : Table C.book} {b : Final C f S} {X : Scaling S} (hX : FirstExtension b X) : Crest X := by
  constructor
  · intro d t Q clean L hL
    simpa only [sub_self] using (measured_tends Q clean X hX).sub (finite_leading Q clean L hL)
  · intro d t Q clean invert
    obtain ⟨φ,report⟩ := squareSolve Q invert
    obtain ⟨B,small,solved,tests⟩ := actual_square Q invert clean X hX
    refine ⟨φ,report,finite_leading Q clean,?_,B,small,solved,?_⟩
    · intro L hL p j
      exact Reports.deletion (x := fun _ => white Q) (D := fun i m => finite Q L m i)
        report (finite_leading Q clean L hL) p j
    intro L hL p n R hR
    have zero : Tendsto (fun m => readJet φ p 0 (chart R) (finite Q L m) (finite R L m))
        atTop (𝓝 (chart R (white R,0))) := by
      simp_rw [readJet, iteratedDeriv_zero, curve_zero]
      have joint := (finite_leading R hR L hL).prodMk_nhds
        (report.diff.continuousAt.tendsto.comp (finite_leading Q clean L hL))
      rw [report.fixes] at joint
      exact ((chart_diff R).continuous.tendsto _).comp joint
    simpa only [sub_self] using (tests R hR).sub zero

private theorem parity_nearby {G : Gauge} {F : Frames G} {d k : ℕ} {Q : Conditions F d k}
    {J : Module.End ℝ (Fin k → ℝ)} (fair : Fair Q J) {φ : Ledger Q → Buffer F d}
    (report : Reports (chart Q) (white Q) 0 φ) (L : Side) (clean : CleanProfiles Q)
    (hL : 1 < L.val) (p : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ t in 𝓝 (0:ℝ),
      φ (curve (finite Q L i) p (-t)) = twice F d (φ (curve (finite Q L i) p t)) := by
  have limitQ := finite_leading Q clean L hL
  let u (i : ℕ) := curve (finite Q L i) p
  have hu (i : ℕ) := (curve_diff (finite Q L i) p).continuous.tendsto (0:ℝ)
  simp only [curve_zero] at hu
  change ∀ i, Tendsto (u i) (𝓝 0) (𝓝 (finite Q L i 0)) at hu
  have reflected : Tendsto (twice F d) (𝓝 0) (𝓝 0) := by
    convert! (twice_cont F).tendsto 0 using 2
    exact (map_zero ..).symm
  have localSolve : ∀ᶠ v : Ledger Q × Ledger Q in 𝓝 (white Q,white Q), ∀ᶠ w in 𝓝 v,
      chart Q (w.1,φ w.1) = chart Q (white Q,0) ∧
      (chart Q (w.2,twice F d (φ w.1)) = chart Q (white Q,0) ↔ φ w.2 = twice F d (φ w.1)) := by
    apply eventually_eventually_nhds.2
    have shifted := report.diff.continuousAt.tendsto.comp
      (continuousAt_fst : ContinuousAt (Prod.fst : Ledger Q × Ledger Q → Ledger Q) (white Q,white Q)).tendsto
    rw [report.fixes] at shifted
    exact (continuousAt_fst.eventually report.curves).and
      ((continuousAt_snd.prodMk_nhds (reflected.comp shifted)).eventually report.strict)
  filter_upwards [(limitQ.prodMk_nhds limitQ).eventually localSolve] with i hi
  have refl : Tendsto (-· : ℝ → ℝ) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  filter_upwards [((hu i).prodMk_nhds ((hu i).comp refl)).eventually hi] with t ht
  exact ht.2.mp ((fair.mirrors ..).trans ((congrArg J ht.1).trans fair.center.symm))

/-- The halo at the preceding block pays the unamplified fourth power in
Plenty. At level zero both use block zero and the support exponent can increase. -/
private theorem plenty_of_halo {G : Gauge} (hG : G.Simple) (C : Family G)
    (halo : OPE.HaloGate C.path.levels) : Ribbons.Plenty C := by
  let a := C.path.levels
  intro i
  let m := i-1
  have hidx : i ≤ m+1 := by dsimp [m]; omega
  have hprev : m ≤ i := Nat.sub_le ..
  have hprice : (a.budget i).supportExponent ≤ (a.budget (m+1)).supportExponent :=
    a.fits.deepExp hidx
  have hlength : ((a.S.block m).val:ℝ)^4 ≤
      (OPE.haloUnits (a.S.block m) (a.budget m).B (a.budget (m+1)).B : ℝ) := by
    unfold OPE.haloUnits
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have hcover : (1:ℝ) ≤ (((a.budget m).B:ℝ) + ((a.budget (m+1)).B:ℝ) + 1)^2 := by
      nlinarith only [Nat.cast_nonneg (α:=ℝ) (a.budget m).B, Nat.cast_nonneg (α:=ℝ) (a.budget (m+1)).B,
        sq_nonneg (((a.budget m).B:ℝ) + ((a.budget (m+1)).B:ℝ))]
    linarith only [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (a.S.block m).val) hcover]
  have hscale : Monotone a.S.scale := monotone_nat_of_le_succ fun k => by
    rw [Schedule.scale_succ]
    exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (a.S.block k).pos))
  have hats : a.clock.hatBeta m ≤ a.clock.hatBeta i := by
    change a.clock.bar + G.slopeConstant * a.S.scale m ≤ a.clock.bar + G.slopeConstant * a.S.scale i
    linarith only [mul_le_mul_of_nonneg_left (hscale hprev) (Gauge.slopeConstant_pos hG).le]
  change ((a.budget i).supportExponent + 1) * ((a.S.block m).val:ℝ)^4 ≤ _
  apply le_trans _ ((halo m).trans (Real.sqrt_le_sqrt hats))
  exact mul_le_mul (add_le_add hprice (le_refl (1 : ℝ))) hlength (by positivity)
    (by linarith only [(a.budget (m+1)).exponent_pos])

/-- Attach the determining and parity board to the caller's first extension. -/
theorem parity_board_on {G : Gauge} {C : Family G} {f : Extraction.Order} {S : Table C.book}
    (hg : G.Simple) {b : Final C f S} {X : Scaling S} (first : FirstExtension b X) :
    Crest X ∧ ∃ (n : ℕ) (Q : Conditions C.labels 4 n) (φ : Ledger Q → Buffer C.labels 4)
      (J : Module.End ℝ (Fin n → ℝ)),
      square Q ∧ CleanProfiles Q ∧ BoardAttains Q X φ ∧ Resident b X φ ∧ Fair Q J ∧ ParityFields φ := by
  have crest := recovered_crest first
  obtain ⟨_,s,n,generators,det,_⟩ := square_of_frozen C.labels 4 (Rigid.frozen_four C.labels hg)
  obtain ⟨J,square,fair⟩ := make_pairing _ _ s generators det
  let Q := paired C.labels 4 s generators J
  have clean : CleanProfiles Q := fun i => ⟨(duo C.labels 4 s i).f,rfl⟩
  obtain ⟨φ,board⟩ := crest.position _ _ _ clean square
  exact ⟨crest,n,Q,φ,J,square,clean,board,residency b X first hg clean board,
    fair,⟨fun P L hL p _ => (parity_nearby fair board.patch L clean hL p).mono
      (fun _ hi => reverse_jet P _ _ hi)⟩⟩

/-- One funded family, one extracted table and one determining board for both endpoints. -/
theorem funded_position_parity {G : Gauge} (hg : G.Simple) {c : ℝ} (hc : 0 < c) :
    let C := (Independent.fundedRun hg hc).family
    C.path.levels.clock.kernel.penalty = c ∧ Extraction.Wcmain C ∧ Ribbons.Materials C ∧
    Ribbons.Plenty C ∧ ∀ f : Extraction.Order,
      ∃ (g : Extraction.Order) (S : Table C.book) (b : Final C (f.refine g) S) (X : Scaling S),
        FirstExtension b X ∧ Crest X ∧ ∃ (n : ℕ) (Q : Conditions C.labels 4 n)
          (φ : Ledger Q → Buffer C.labels 4) (J : Module.End ℝ (Fin n → ℝ)),
          square Q ∧ CleanProfiles Q ∧ BoardAttains Q X φ ∧ Resident b X φ ∧ Fair Q J ∧ ParityFields φ := by
  let R := Independent.fundedRun hg hc
  obtain ⟨T,W,penalty,paid,_⟩ := (source_run_selection hg hc).choose_spec
  have ties := (R.again hg).1
  obtain ⟨_,_,velour,_⟩ := R.bought _ R.tuning.receipts _ R.accepts R.stories R.doors R.makes R.carries R.books
  have materials : Ribbons.Materials R.family :=
    ⟨hg,R.makes,⟨_,R.t,R.stories,rfl⟩,ties.tabs,_,R.doors,_,_,R.w,velour,ties.scrim⟩
  refine ⟨penalty,ties.control,materials,plenty_of_halo hg R.family paid.halo,fun f => ?_⟩
  obtain ⟨g,_,_,w,S,b,X,_,_,_,_,_,first,_⟩ := funded_refinements.{0} W hg paid f
  exact ⟨g.refine w,S,b,X,first,parity_board_on hg first⟩

theorem normalized_four {G : Gauge} (hg : G.Simple) {p : ℝ} (hp : 0 < p) : ∃ C : Family G,
    C.path.levels.clock.kernel.penalty=p ∧ Extraction.Wcmain C ∧
    Ribbons.Materials C ∧ Ribbons.Plenty C ∧ ∀ f : Extraction.Order,
      ∃ (g : Extraction.Order) (S : Table C.book) (b : Final C (f.refine g) S),
        ∃ X : Scaling S, FirstExtension b X ∧ FourMeters b X := by
  obtain ⟨penalty,controls,materials,plenty,orders⟩ := funded_position_parity hg hp
  refine ⟨(Independent.fundedRun hg hp).family,penalty,controls,materials,plenty,fun f => ?_⟩
  obtain ⟨g,S,b,X,first,crest,n,Q,φ,_,square,clean,board,resident,_⟩ := orders f
  exact ⟨g,S,b,X,first,crest,n,Q,φ,square,clean,board,resident⟩

theorem parityEndpoint {G : Gauge} (hg : G.Simple) {c : ℝ} (hc : 0 < c) : ∃ C : Family G,
    C.path.levels.clock.kernel.penalty=c ∧ Extraction.Wcmain C ∧ Ribbons.Materials C ∧ Ribbons.Plenty C ∧
    ∀ f : Extraction.Order, ∃ (g : Extraction.Order) (S : Table C.book) (b : Final C (f.refine g) S),
      ∃ X : Scaling S, FirstExtension b X ∧ Crest X ∧ ∃ (n : ℕ) (Q : Conditions C.labels 4 n)
        (φ : Ledger Q → Buffer C.labels 4) (J : Module.End ℝ (Fin n → ℝ)),
        CleanProfiles Q ∧ BoardAttains Q X φ ∧ Resident b X φ ∧ Fair Q J ∧ ParityFields φ := by
  obtain ⟨penalty,controls,materials,plenty,orders⟩ := funded_position_parity hg hc
  refine ⟨(Independent.fundedRun hg hc).family,penalty,controls,materials,plenty,fun f => ?_⟩
  obtain ⟨g,S,b,X,first,crest,n,Q,φ,J,_,clean,board,resident,fair,fields⟩ := orders f
  exact ⟨g,S,b,X,first,crest,n,Q,φ,J,clean,board,resident,fair,fields⟩

end OctoberRecovery

open Lean Elab Command Meta in
run_cmd liftTermElabM do
  for (recovered, original) in [
    (``OctoberRecovery.finite_leading, ``YM.Pert.Position.finite_leading),
    (``OctoberRecovery.low_read, ``YM.Pert.Parity.low_read),
    (``OctoberRecovery.normalized_four, ``YM.Pert.Position.normalized_four),
    (``OctoberRecovery.parityEndpoint, ``YM.Pert.Parity.parityEndpoint)] do
    let r ← getConstInfo recovered
    let o ← getConstInfo original
    unless r.levelParams.length == o.levelParams.length do throwError "Different universes at {recovered}"
    let expected := o.type.instantiateLevelParams o.levelParams (r.levelParams.map Level.param)
    unless r.type == expected || (← isDefEq r.type expected) do
      throwError "Different type at {recovered}: expected {expected} and found {r.type}"
    logInfo m!"{recovered} matches {original}"

#print axioms OctoberRecovery.finite_leading
#print axioms OctoberRecovery.low_read
#print axioms OctoberRecovery.parity_board_on
#print axioms OctoberRecovery.funded_position_parity
#print axioms OctoberRecovery.normalized_four
#print axioms OctoberRecovery.parityEndpoint
