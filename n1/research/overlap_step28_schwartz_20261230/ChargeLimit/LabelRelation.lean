import ChargeLimit.EnvelopeBoundary

/-! Transferring a scalar relation between two label lists across
the Euclidean projection and the boundary. A zero coefficient is
allowed, including when the two time factors differ. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {l r : Fin k → Paper.Field} {z : ℂ} {D E : Data}

lemma continuation_smul (z : ℂ) (F : Functional k) (x : ComplexPoints k) :
    continuation (z • F) x = z * continuation F x := by
  unfold continuation
  split
  · rfl
  simp

lemma project_smul (hp : z * factor l = z * factor r)
    (F : Functional k) (f : Points k → ℂ) :
    project l (continuation (z • F)) f = z * project r (continuation F) f := by
  rw [project,project,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [continuation_smul]
  linear_combination (f x * continuation F (euclidean x)) * hp

lemma Realizes.smul (hp : z * factor l = z * factor r)
    {F : Functional k} (h : Realizes E r F)
    (he : ∀ f : 𝓢(Points k,ℂ), TimeOrdered f → D.get l f = z * E.get r f) :
    Realizes D l (z • F) := by
  refine ⟨fun n g hg φ => ?_,fun f hf => ?_⟩
  · simp [h.cuts n g hg]
  rw [project_smul hp,he f hf,h.ordered f hf]

theorem moment_relation (hd : Envelope D) (he : Envelope E)
    (hp : z * factor l = z * factor r) :
    (∀ f : 𝓢(Points k,ℂ), TimeOrdered f → D.get l f = z * E.get r f) ↔
    ∀ f : Fin k → Test, D.moment (tuple l f) = z * E.moment (tuple r f) := by
  have hl := envelope_iff.mp hd l
  have hr := envelope_iff.mp he r
  constructor
  · intro h f
    rw [(hr.smul hp h).moment,hr.moment]
    rfl
  intro hm f hf
  let A : Functional k := (z • E.momentum r).comp (fourierInvCLM ℂ _)
  have ha : ReadsProducts D.moment l A := by
    intro v P _ hP
    have hx : P = productTest v := by ext1 x; rw [product_apply,hP]
    rw [hx,hm,hr.moment]
    rfl
  have hu : D.momentum l = z • E.momentum r := by
    rw [Data.momentum,ha.unique]
    ext1 φ
    change z * E.momentum r (𝓕⁻ (𝓕 φ)) = _
    rw [fourierInv_fourier_eq]
    rfl
  rw [hl.ordered _ hf,hu,project_smul hp,hr.ordered _ hf]

end ChargeLimit.Reconstruction
