import TargetBareTransport.FiniteBound

/-! The same cutoff indices work for bare polynomials and the full mixed array, in both directions. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}

def bareLimit (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (φ : ℕ → ℕ) (T : ℕ → Word Bare → ℂ) : Prop :=
  ∀ m w, Separate (p m) w →
    Tendsto (fun n => bareValue (p m) (β m (φ n)) c (N m (φ n)) (mix m (φ n)) w)
      atTop (𝓝 (T m w))

def restrict (ι : Bare →ₗ[ℂ] X.R) (T : ℕ → Word X.R → ℂ) : ℕ → Word Bare → ℂ :=
  fun m w => T m (words ι w)

theorem restrict_limit (h : IsBare X mix ι) {T : ℕ → Word X.R → ℂ}
    (lim : X.CutoffLimit c β φ T) : bareLimit p N c β mix φ (restrict ι T) := by
  intro m w hw
  simpa only [polynomials h,restrict] using lim m _ ((separate ι).mpr hw)

theorem recover (h : IsBare X mix ι) (hc : IsCutoff c)
    (s : marked p N c β Z mix ref) (f : X.R → Input) (hf : ∀ r, evaluate X ι (f r) = r)
    (m : ℕ) (w : Word X.R) (hw : Separate (p m) w) :
    Tendsto (fun n => X.value c β m n w -
      bareValue (p m) (β m n) c (N m n) (mix m n) (words (replace ref ∘ f) w)) atTop (𝓝 0) := by
  have a := difference h hc ((marked_iff h).mp s) m _ ((separate f).mpr hw)
  rw [cancel _ f hf] at a
  simpa only [words,List.map_map,Function.comp_def] using a

theorem recover_limit (h : IsBare X mix ι) (hc : IsCutoff c) (s : marked p N c β Z mix ref)
    (f : X.R → Input) (hf : ∀ r, evaluate X ι (f r) = r)
    (mono : StrictMono φ) {T : ℕ → Word Bare → ℂ} (l : bareLimit p N c β mix φ T) :
    X.CutoffLimit c β φ (fun m w => T m (words (replace ref ∘ f) w)) := by
  intro m w hw
  have e := ((recover h hc s f hf m w hw).comp mono.tendsto_atTop).add
    (l m _ ((separate (replace ref ∘ f)).mpr hw))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using e

theorem recover_eq (h : IsBare X mix ι) (hc : IsCutoff c) (s : marked p N c β Z mix ref)
    (f : X.R → Input) (hf : ∀ r, evaluate X ι (f r) = r)
    (mono : StrictMono φ) {T : ℕ → Word X.R → ℂ} (l : X.CutoffLimit c β φ T)
    (m : ℕ) (w : Word X.R) (hw : Separate (p m) w) :
    T m w = restrict ι T m (words (replace ref ∘ f) w) :=
  tendsto_nhds_unique (l m w hw)
    (recover_limit h hc s f hf mono (restrict_limit h l) m w hw)

end
end TargetBareTransport

#print axioms TargetBareTransport.bareLimit
#print axioms TargetBareTransport.restrict
#print axioms TargetBareTransport.restrict_limit
#print axioms TargetBareTransport.recover
#print axioms TargetBareTransport.recover_limit
#print axioms TargetBareTransport.recover_eq
