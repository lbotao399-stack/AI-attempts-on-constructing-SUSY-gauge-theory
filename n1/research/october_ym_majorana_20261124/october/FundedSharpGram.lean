-- SPDX-License-Identifier: Apache-2.0
import SharpGramRoots
import FundedMargins
import OctoberConstruction
import OctoberFinal
import OctoberPositionParity

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace OctoberRecovery.Sharp
open YangMills YM YM.Spec YM.Nonperturbative YM.OPE YM.OPE.Orbits
open YM.PhysicalNext.Repeat.Legato YM.PhysicalNext.Repeat.Daisy.Charity.RG12
open YM.Pert YM.Pert.Position YM.Pert.Parity YM.Climb YM.SharpGram Filter
open scoped Topology

/-- The same campaign pays for the Gram fits on every final table for which
    the given run supplies OPE services. -/
theorem funded_table {G : Gauge} (hG : G.Simple) {R : Run G} {T : Campaign R}
    {Δ : Decal G} (W : Campaign.Pillars R T) (paid : R2I.Funded Δ R T)
    {o : Extraction.Order} {S : Table R.family.book} (F : Final R.family o S)
    (services : Services R.family o S) :
    (Extraction.Order.mk Extraction.Sequence.full o.per).Ordered R.family S ∧
    Facilities R.family o S ∧ Dense.Coverage R.family F.room.cutoff ∧
    ∀ U : Ultrafilter (ℕ×ℕ), (U : Filter _) ≤ o.fuse → ∀ D : ℕ,
      Nonempty (Weak.Portfolio R.family F.room.cutoff D U) ∧
      ∀ X : Weak.Portfolio R.family F.room.cutoff D U,
        ∃ Y : ℕ → ∀ d : ℕ, YM.Spin.change S d, PricedIn F X Y ∧
        ∀ d : Fin (D+1), Tendsto (fun k => Weak.Portfolio.inBasis F X k d (Y k d)) atTop
          (𝓝 (Weak.Portfolio.model R.family d)) := by
  have fac : Facilities R.family o S := ⟨services, _, _, _, paid.logPackage W hG⟩
  exact ⟨FullVolume.Final.from_spec o ⟨F⟩ (paid.jewel W hG).fullMesh,
    fac, paid.coverage, for_table F fac paid.coverage⟩

/-- One extraction of the prescribed funded run provides the public reader,
    contact devices, scaling sequence, parity board, and all sharp Gram fits. -/
theorem public_parity_gram (g : GaugeGroup) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b) :
    let C := (Independent.fundedRun (GaugeGroup.coreSimple hg) hb).family
    C.path.levels.clock.kernel.penalty = b ∧ WilsonRegularity (wilsonFamily C) ∧
    (∀ p n : ℕ, ∀ v : Fin n → C.book.Token, ∃ z : YM.Points n → ℂ,
      ∀ k : ℕ, UVExtension.Poppy.Margins C n p k v z) ∧
    ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (B : ℕ → ℝ) (S : Table C.book)
      (F : Final C (p.refine q) S) (L : EveryPhase.Almanac F)
      (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
      (M : Contacts.Devices F.sector.derivatives) (X : Scaling S),
      (∀ m, (p.refine q).limits (fun _ => True) (fun N k => C.path.β N k m) (B m)) ∧
      Tendsto (fun m => B m / C.S.scale m) atTop (𝓝 g.core.slopeConstant) ∧
      (B 0 = C.path.levels.clock.bar ∧ StrictMono B ∧ ∀ m n, m < n →
        |(B n - B m) / (C.S.scale n - C.S.scale m) - g.core.slopeConstant| ≤
          min (g.core.slopeConstant / 4) (((C.path.levels.clock.J (m+1) : ℝ)^2)⁻¹)) ∧
      (Extraction.Order.mk Extraction.Sequence.full (p.refine q).per).Ordered C S ∧
      EveryPhase.Completed F L ∧ M.basis = Q.port ∧ AllShapes F Q.port ∧
      (hierarchy F Q).Properties (p.refine q).per ∧ (hierarchy F Q).Contacts ∧
      YMReview.OPE.CommonOPE (hierarchy F Q) ∧ FirstExtension F X ∧ Crest X ∧
      (∃ (n : ℕ) (A : Conditions C.labels 4 n) (φ : Ledger A → Buffer C.labels 4)
          (J : Module.End ℝ (Fin n → ℝ)),
        square A ∧ CleanProfiles A ∧ BoardAttains A X φ ∧ Resident F X φ ∧
        Fair A J ∧ ParityFields φ) ∧
      Facilities C (p.refine q) S ∧ Dense.Coverage C F.room.cutoff ∧
      ∀ U : Ultrafilter (ℕ×ℕ), (U : Filter _) ≤ (p.refine q).fuse → ∀ D : ℕ,
        Nonempty (Weak.Portfolio C F.room.cutoff D U) ∧
        ∀ V : Weak.Portfolio C F.room.cutoff D U,
          ∃ Y : ℕ → ∀ d : ℕ, YM.Spin.change S d, PricedIn F V Y ∧
          ∀ d : Fin (D+1), Tendsto (fun k => Weak.Portfolio.inBasis F V k d (Y k d)) atTop
            (𝓝 (Weak.Portfolio.model C d)) := by
  let hG := GaugeGroup.coreSimple hg
  let R := Independent.fundedRun hG hb
  obtain ⟨T,W,penalty,paid,_⟩ := (source_run_selection hG hb).choose_spec
  refine ⟨penalty,regular R.family hg R.makes,funded_margins hG W paid,fun p => ?_⟩
  obtain ⟨q,B,S,F,L,Q,M,X,limits,running,secants,_,_,_,core,_,ope,_,trace,same,contacts,_,_,first,_⟩ :=
    analytic_at_order.{0,0} hG W paid p
  obtain ⟨ordered,fac,coverage,prices⟩ := funded_table hG W paid F core.services
  obtain ⟨props,fullContacts,common⟩ :=
    public_of_final hg F L Q M ordered core.reconstruction ope trace contacts
  obtain ⟨crest,board⟩ := parity_board_on hG first
  exact ⟨q,B,S,F,L,Q,M,X,limits,running,secants,ordered,core.reconstruction,same,
    core.services.everything F Q.port Q.spans,props,fullContacts,common,first,crest,board,
    fac,coverage,prices⟩

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.funded_table
#print axioms OctoberRecovery.Sharp.public_parity_gram
