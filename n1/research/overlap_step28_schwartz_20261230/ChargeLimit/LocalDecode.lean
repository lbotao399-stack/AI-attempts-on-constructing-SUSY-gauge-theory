import ChargeLimit.PatchFormula

/-! A decoder with only finite linear combinations and scalar
sequence limits. The regulator limit is taken first. No point
evaluation of a distribution at coincident times is used. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap Topology FourierTransform
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {D E : Data} {L : Regulators}

namespace Patch
variable (P : Patch k) (l : Fin k → Paper.Field)

def weights (f : Fin k → Test) := (P.formula l (𝓕⁻ (productTest f))).choose

def finite (L : Regulators) (f : Fin k → Test) (n m : ℕ) : ℂ :=
  Finsupp.linearCombination ℂ (fun i => L.correlation l (P.test i) m) (P.weights l f n)

lemma inner_limit (hc : L.Converges) (f : Fin k → Test) (n : ℕ) :
    Tendsto (P.finite l L f n) atTop
      (𝓝 (Finsupp.linearCombination ℂ (P.values l L.table) (P.weights l f n))) := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum]
  exact tendsto_finsetSum _ fun i _ => (hc.limit l _ (P.location i).1).const_smul _

lemma outer_limit (hc : L.Converges) (he : Envelope L.table) (f : Fin k → Test) :
    Tendsto (fun n => limUnder atTop (P.finite l L f n)) atTop
      (𝓝 (L.table.moment (tuple l f))) := by
  have ha (n : ℕ) := (P.inner_limit l hc f n).limUnder_eq
  simp_rw [(envelope_iff.mp he l).moment,ha]
  exact (P.formula l (𝓕⁻ (productTest f))).choose_spec L.table he

theorem momentum_unique (hd : Envelope D) (he : Envelope E)
    (h : P.values l D = P.values l E) : D.momentum l = E.momentum l := by
  ext1 φ
  obtain ⟨q,hq⟩ := P.formula l φ
  exact tendsto_nhds_unique_of_eventuallyEq (hq _ hd) (hq _ he)
    (Eventually.of_forall fun _ => by rw [h])

theorem determines (hd : Envelope D) (he : Envelope E)
    (h : ∀ l, P.values l D = P.values l E) : Agrees D E k := by
  intro r f hf
  rw [(envelope_iff.mp hd r).ordered f hf,(envelope_iff.mp he r).ordered f hf,
    P.momentum_unique r hd he (h r)]

end Patch

def decoded (P : ∀ k, Patch k) (L : Regulators) (w : Word) : ℂ :=
  limUnder atTop (fun n => limUnder atTop
    ((P w.length).finite (fun i => (w.get i).1) L (fun i => (w.get i).2) n))

theorem Sampled.decoded_eq {P : ∀ k, Patch k} (h : Sampled P L) :
    decoded P L = L.table.moment := by
  obtain ⟨hc,he⟩ := (sampled_iff _).mp h
  funext w
  have ht := ((P w.length).outer_limit (fun i => (w.get i).1) hc he
    (fun i => (w.get i).2)).limUnder_eq
  simpa only [decoded,tuple,Prod.mk.eta,List.ofFn_get] using ht

end ChargeLimit.Reconstruction
