import ChargeLimit.Variance
import ChargeLimit.BoundaryUnique

/-! The ordered table of an ergodic state is extreme. Domination of
the mean squared norms on the compact polynomial domain already
suffices. Sectorwise ergodicity and positive energy are not used. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Ordered
open Physical GNS

variable {S : Type*} [MeasurableSpace S] {P : Measure S} {D : Data}
  {m : S → Word → ℂ} {E : S → Data} {C : ℝ}

theorem BasicData.extreme_word (h : BasicData D) (g : Dominates P m D.moment C)
    (hs : ∀ᵐ s ∂P, InvariantState (m s)) {w : Word} (hw : CompactWord w) :
    ∀ᵐ s ∂P, m s w = D.moment w := by
  let a := fun s => ‖m s w - D.moment w‖^2
  have hi : Integrable a P := (g.variance hs hw (D.moment w) (d:=0)
    (Submodule.zero_mem _)).1
  have ha : 0 ≤ᵐ[P] a := Eventually.of_forall fun _ => sq_nonneg _
  have hl : (∫ s, a s ∂P) ≤ 0 := by
    have ht : Tendsto (fun n => C * node n^2) atTop (𝓝 0) := by
      simpa using ((node_tendsto.mono_right nhdsWithin_le_nhds).pow 2).const_mul C
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    obtain ⟨d,hd,hq⟩ := compact_ergodic h (ket w) _ (node_pos n)
    simp only [center,gram_ket,entry] at hq
    exact (g.variance hs hw (D.moment w) hd).2.trans (mul_le_mul_of_nonneg_left hq.le g.nonneg)
  have hz := (integral_eq_zero_iff_of_nonneg_ae ha hi).mp
    (le_antisymm hl (integral_nonneg_of_ae ha))
  filter_upwards [hz] with s he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

theorem BasicData.extreme (h : BasicData D) (B : TestFamily)
    (g : Dominates P (fun s => (E s).moment) D.moment C)
    (hs : ∀ᵐ s ∂P, Regular (E s) ∧ InvariantState (E s).moment) :
    ∀ᵐ s ∂P, ∀ k, Agrees (E s) D k := by
  have ht : ∀ᵐ s ∂P, ∀ w : B.Code, (E s).moment (B.decode w) = D.moment (B.decode w) :=
    ae_all_iff.mpr fun w => h.extreme_word g (hs.mono fun _ e => e.2) (B.compact w)
  filter_upwards [hs,ht] with s he hw
  exact (agrees_iff_countable he.1 h.regular B).mpr hw

theorem BasicData.extreme_mean (h : BasicData D)
    (g : CompactMean P (fun s => (E s).moment) D.moment) (hs : ∀ᵐ s ∂P, BasicData (E s)) :
    ∀ᵐ s ∂P, ∀ k, Agrees (E s) D k := by
  obtain ⟨B⟩ := test_family_exists
  exact h.extreme B g.dominates (hs.mono fun _ e => ⟨e.regular,e.numbers.state⟩)

end ChargeLimit.Ordered
