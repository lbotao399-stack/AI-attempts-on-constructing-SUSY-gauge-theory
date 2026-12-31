import ChargeLimit.NullWeights
import ChargeLimit.FiniteSpectrum

/-! The law of the ordered vacuum tables is unique among finite
decompositions. This concerns the total mass of each observable
sector, not individual parameter labels or null sets. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical GNS

def Respects (G : Data → ℂ) : Prop :=
  ∀ A B, (∀ k, Agrees A B k) → G A = G B

theorem NullWeights.test {ι : Type} [Fintype ι] {D : ι → Data} {p : ι → ℂ}
    (hs : ∀ i, BasicData (D i)) (h : NullWeights D p) {G : Data → ℂ} (hg : Respects G) :
    ∑ i, p i * G (D i) = 0 := by
  classical
  let U := Set.range (fun i => (D i).moment)
  haveI : Fintype (↥U) := (Set.finite_range _).fintype
  choose j hj using fun u : ↥U => u.property
  have he (i : ι) : p i * G (D i) =
      ∑ u : ↥U, (if (D i).moment = u.val then p i else 0) * G (D (j u)) := by
    let u : ↥U := ⟨_,Set.mem_range_self i⟩
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · rw [if_pos (show (D i).moment = u.val from rfl)]
      exact congrArg (p i * ·) (hg _ _ ((agrees_iff (hs i).regular (hs (j u)).regular).mpr
        (hj u).symm))
    · intro t _ ht
      rw [if_neg (show (D i).moment ≠ t.val from fun e => ht (Subtype.ext (Eq.symm e))),zero_mul]
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun u _ => by rw [← Finset.sum_mul,h.isolate hs u.val,zero_mul]

variable {S S' : Type} [MeasurableSpace S] [MeasurableSpace S']
  {P : Measure S} {P' : Measure S'} {D : S → Data} {E : S' → Data}
  {L L' : Regulators}

theorem finite_law (h : SignedLimits L P D) (hf : FiniteTables P D)
    (hs : ∀ᵐ s ∂P, BasicData (D s))
    (g : SignedLimits L' P' E) (gf : FiniteTables P' E) (gs : ∀ᵐ t ∂P', BasicData (E t))
    (ha : ∀ k, Agrees L.table L'.table k) {G : Data → ℂ} (hg : Respects G) :
    (∫ s, G (D s) ∂P) = ∫ t, G (E t) ∂P' := by
  obtain ⟨ι,F,R,p,hr,_,hm⟩ := h.list_tables hf hs
  obtain ⟨κ,A,Q,q,hq,_,hn⟩ := g.list_tables gf gs
  have hu := (h.word_mean hf (hs.mono fun _ w => w.regular)).2
  have hv := (g.word_mean gf (gs.mono fun _ w => w.regular)).2
  let B : ι ⊕ κ → Data := Sum.elim (D ∘ R) (E ∘ Q)
  let r : ι ⊕ κ → ℂ := Sum.elim p (fun j => -q j)
  have hb : ∀ i, BasicData (B i) := by rintro (i|i); exact hr i; exact hq i
  have hz : NullWeights B r := by
    intro w
    have hc : Respects (fun C => C.moment w) := fun _ _ hx => (hx w.length).moment _
    rw [Fintype.sum_sum_type]
    simp only [B,r,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,neg_mul,Finset.sum_neg_distrib,
      ← sub_eq_add_neg,sub_eq_zero]
    exact (hm _ hc).mean.symm.trans ((hu w).mean.trans
      (((ha w.length).moment w).trans ((hv w).mean.symm.trans (hn _ hc).mean)))
  have he := hz.test hb hg
  rw [Fintype.sum_sum_type] at he
  rw [(hm G hg).mean,(hn G hg).mean]
  simpa only [B,r,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,neg_mul,Finset.sum_neg_distrib,
    ← sub_eq_add_neg,sub_eq_zero] using he

theorem class_mass (h : SignedLimits L P D) (hf : FiniteTables P D)
    (hs : ∀ᵐ s ∂P, BasicData (D s))
    (g : SignedLimits L' P' E) (gf : FiniteTables P' E) (gs : ∀ᵐ t ∂P', BasicData (E t))
    (ha : ∀ k, Agrees L.table L'.table k) (u : Observation → ℂ) :
    P.real {s | (D s).key = u} = P'.real {t | (E t).key = u} := by
  classical
  let G (C : Data) : ℂ := if C.key = u then 1 else 0
  have hg : Respects G := fun _ _ hx => by unfold G; rw [key_eq.mpr hx]
  have he := finite_law h hf hs g gf gs ha hg
  rw [show (fun s => G (D s)) = {s | (D s).key = u}.indicator (fun _ => (1:ℂ)) from rfl,
    show (fun s => G (E s)) = {s | (E s).key = u}.indicator (fun _ => (1:ℂ)) from rfl,
    integral_indicator₀ (h.measurable_class hf u),integral_indicator₀ (g.measurable_class gf u),
    setIntegral_const,setIntegral_const,Complex.real_smul,Complex.real_smul,mul_one,mul_one] at he
  exact Complex.ofReal_injective he

end ChargeLimit.Ordered
