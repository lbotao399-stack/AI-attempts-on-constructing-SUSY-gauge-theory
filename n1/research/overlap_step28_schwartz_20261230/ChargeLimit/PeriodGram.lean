import ChargeLimit.PeriodCauchy
import ChargeLimit.BridgeProbes

/-! The list used in the finite approximation remains dense in
the limit. The resulting form is genuinely sesquilinear and
positive semidefinite on the entire formal space. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open scoped InnerProductSpace
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {M : ℕ → Entries D} {r : ℕ → D} {i : ℕ → ℕ}

def ReadsGram (M : ℕ → Entries D) (G : Entries D) :=
  ∀ x y, Tendsto (fun n => M n x y) atTop (𝓝 (G x y))

lemma Stable.reads (h : Stable M) : ∃ G, ReadsGram M G := by
  choose f hf using fun x y => cauchySeq_tendsto_of_complete (h x y)
  let L (x : D) : D →ₗ[ℂ] ℂ := {
    toFun := f x
    map_add' := fun u v => tendsto_nhds_unique (hf _ _) (((hf x u).add (hf x v)).congr
      (fun _ => (map_add _ _ _).symm))
    map_smul' := fun c u => tendsto_nhds_unique (hf _ _) (((hf x u).const_smul c).congr
      (fun _ => (map_smul _ _ _).symm))
  }
  let G : Entries D := {
    toFun := L
    map_add' := by
      intro x y
      ext1 z
      exact tendsto_nhds_unique (hf _ _) (((hf x z).add (hf y z)).congr
        (fun n => by simp only [map_add,LinearMap.add_apply]))
    map_smul' := by
      intro c x
      ext1 z
      exact tendsto_nhds_unique (hf _ _) (((hf x z).const_smul (star c)).congr
        (fun n => by simp only [map_smulₛₗ,LinearMap.smul_apply,starRingEnd_apply]))
  }
  exact ⟨G,hf⟩

namespace ReadsGram
variable (a : ReadsGram M G)
include a

lemma lengths (x : D) :
    Tendsto (fun n => wordNorm (M n) x) atTop (𝓝 (wordNorm G x)) :=
  (Complex.continuous_re.continuousAt.tendsto.comp (a x x)).sqrt

theorem gram (h : GramTest M r) : Gram G where
  adjoint x y := tendsto_nhds_unique (a x y).star ((a y x).congr'
    ((h.positive x y).mono fun _ hp => (plane_pair hp).1.symm))
  positive x := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (a x x))
    ((h.positive x x).mono fun _ hp => (plane_pair hp).2)

theorem total (h : GramTest M r) : Bridge.Total G r := by
  intro x ε he
  obtain ⟨k,hk⟩ := h.dense x (ε/2) (by positivity)
  have ht := le_of_tendsto (a.lengths (x-r k)) (hk.mono fun _ hn => hn.le)
  refine ⟨k,?_⟩
  have hs := (a.gram h).positive (x-r k)
  exact (Real.sqrt_lt hs he.le).mp (ht.trans_lt (half_lt_self he))

lemma retain {u v : ℕ → ℕ} {N : ℕ → Entries D} (he : M = N ∘ u) (hr : Retains u v) :
    ReadsGram (N ∘ v) G := by
  subst M
  exact fun x y => hr.limit (fun k => N k x y) (a x y)

end ReadsGram

theorem GramTest.limit (h : GramTest M r) : ∃ i : ℕ → ℕ, StrictMono i ∧
    ∃ G, ReadsGram (M ∘ i) G ∧ Gram G ∧ Bridge.Total G r := by
  obtain ⟨i,hi,hs⟩ := h.extract
  obtain ⟨G,hg⟩ := hs.reads
  exact ⟨i,hi,G,hg,hg.gram (h.further hi),hg.total (h.further hi)⟩

end ChargeLimit.Heat.Period
