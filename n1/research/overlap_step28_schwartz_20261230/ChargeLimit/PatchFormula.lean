import ChargeLimit.CountedEnvelope

/-! Stable recovery in the distributional sense. A fixed countable
collection of localized readings per field list suffices. The
coefficient arrays for a given boundary word can be chosen without
looking at the data or at the constants of the estimates. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap Topology FourierTransform
namespace ChargeLimit.Reconstruction.Patch
open Physical Ordered Tubes
variable {k : ℕ} (P : Patch k) (l : Fin k → Paper.Field)

open Classical in
def test (i : Index) : 𝓢(Points k,ℂ) :=
  let f := pointTest (P.center i.1).val i.2
  if InPatch P.region f then f else 0

lemma location (i : Index) : InPatch P.region (P.test i) := by
  unfold test
  dsimp only
  split
  · assumption
  exact InPatch.zero _

def functional (F : Functional k) (i : Index) : ℂ :=
  project l (continuation F) (P.test i)

def reachable : Submodule ℂ 𝓢(Bundle k,ℂ) where
  carrier := {φ | ∃ a : Index →₀ ℂ, ∀ F : Functional k, Restricted F →
    F φ = Finsupp.linearCombination ℂ (P.functional l F) a}
  zero_mem' := ⟨0,fun F _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun F h => by rw [map_add,map_add,ha F h,hb F h]⟩
  smul_mem' := by
    rintro z _ ⟨a,ha⟩
    exact ⟨z • a,fun F h => by rw [map_smul,map_smul,ha F h]⟩

theorem reachable_dense : Dense (P.reachable l : Set 𝓢(Bundle k,ℂ)) := by
  intro φ
  apply closure_of_duals (P.reachable l)
  intro F hF
  have hr : Restricted F := by
    intro n g hg ψ
    exact hF _ ⟨0,fun G h => by rw [map_zero,h n g hg]⟩
  suffices F = 0 by rw [this]; rfl
  apply P.sparse_zero l hr
  intro i
  have hc := (P.center i).property
  apply Eventually.frequently
  filter_upwards [patch_probes hc.2 (P.isOpen.mem_nhds hc.1)] with n hn
  rw [(wick_test l hn.1).choose_spec F hr]
  refine hF _ ⟨Finsupp.single (i,n) 1,fun G hg => ?_⟩
  rw [Finsupp.linearCombination_single,one_smul,← (wick_test l hn.1).choose_spec G hg]
  simp [functional,test,hn]

def values (D : Data) (i : Index) := D.get l (P.test i)

theorem formula (φ : 𝓢(Bundle k,ℂ)) : ∃ q : ℕ → Index →₀ ℂ,
    ∀ D : Data, Envelope D →
    Tendsto (fun n => Finsupp.linearCombination ℂ (P.values l D) (q n)) atTop
      (𝓝 (D.momentum l φ)) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (P.reachable_dense l φ)
  have ha (n : ℕ) : ∃ a : Index →₀ ℂ, ∀ F : Functional k, Restricted F →
      F (u n) = Finsupp.linearCombination ℂ (P.functional l F) a := hu n
  choose q hq using ha
  refine ⟨q,fun D h => ?_⟩
  have hr := envelope_iff.mp h l
  have he : P.values l D = P.functional l (D.momentum l) :=
    funext fun i => hr.ordered _ (P.location i).1
  rw [he]
  exact (((D.momentum l).continuous.tendsto φ).comp ht).congr fun n => hq n _ hr.cuts

end ChargeLimit.Reconstruction.Patch
