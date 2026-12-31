import ChargeLimit.PlaquetteTrajectory

/-! Exact range of the simultaneous strong limits. Only the selected
pair sectors are prescribed. No assertion on other correlations or
on a physical renormalization is made. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

open Ordered
open scoped SchwartzMap

variable {ι : Type} {s : Bool} {L : Regulators} {out : ι → Paper.Field}

theorem programmed (hl : L.Scaling) (hp : Finite.Protected L) (T : ℕ → Controls) :
    Achieves (retuneBoth L T)
      (fun r s => amplitudes (retuneBoth L T) s (canonical s) r) :=
  ⟨⟨hl.cutoff,hl.positive,hl.spacing,hl.period,hl.coupling,
    fun r => program_graded (T r) (hl.parity r)⟩,hp,
    fun r => program_chiral (T r) (L.Z r),fun _ _ => rfl⟩

theorem alternating_limit {W : Matrix Mode Mode ℂ}
    (h : Tendsto (amplitudes L s (canonical s)) atTop (𝓝 W)) : Wᵀ = -W := by
  ext i j : 1
  rw [transpose_apply,neg_apply]
  refine tendsto_nhds_unique (entries.mp h j i) ((entries.mp h i j).neg.congr fun r => ?_)
  have he : (amplitudes L s (canonical s) r)ᵀ = -amplitudes L s (canonical s) r := by
    rw [amplitudes,coefficient,Matrix.transpose_smul,transported_alt,smul_neg]
  exact congrArg (fun B : Matrix Mode Mode ℂ => B i j) he.symm

theorem exact_range (hl : L.Scaling) (hp : Finite.Protected L)
    (D : Bool → Matrix Mode Mode Contact.Dual) :
    (∃ T, ∀ s, Tendsto (correlations (retuneBoth L T) (canonical s)) atTop (𝓝 (D s))) ↔
    ∃ W : Controls, (∀ s, (W s)ᵀ = -W s) ∧
      ∀ s i j, D s i j = W s i j • delta := by
  constructor
  · rintro ⟨T,ht⟩
    choose W hw he using fun s =>
      (((programmed hl hp T).sector s).unsubtracted (D s)).mp (ht s)
    exact ⟨W,fun s => alternating_limit (hw s),he⟩
  rintro ⟨W,hw,he⟩
  obtain ⟨T,ht⟩ := (prescribed hl hp (fun _ => W)).mpr (fun _ => hw)
  refine ⟨T,fun s => ((ht.sector s).unsubtracted (D s)).mpr ⟨W s,?_,he s⟩⟩
  exact tendsto_const_nhds.congr fun r => (ht.values r s).symm

theorem Sector.pointwise (h : Sector L s out) (D : ι → ι → 𝓢(Points 2,ℂ) → ℂ) :
    (∀ i j f, Tendsto (fun r => correlations L out r i j f) atTop (𝓝 (D i j f))) ↔
    ∃ E, Tendsto (correlations L out) atTop (𝓝 E) ∧ ∀ i j f, E i j f = D i j f := by
  constructor
  · intro ht
    have h0 : finitePart L out (fun _ => 0) = correlations L out := by
      funext r
      ext i j f
      change correlations L out r i j f - (0:ℂ) * delta f = _
      rw [zero_mul,sub_zero]
    have hh := h.cauchy_iff (fun _ => 0)
    rw [h0] at hh
    obtain ⟨E,hE⟩ := hh.mp (fun i j f => (ht i j f).cauchySeq)
    exact ⟨E,hE,fun i j f =>
      tendsto_nhds_unique (value_tendsto (entries.mp hE i j) f) (ht i j f)⟩
  rintro ⟨E,he,hv⟩ i j f
  rw [← hv]
  exact value_tendsto (entries.mp he i j) f

theorem pointwise_range (hl : L.Scaling) (hp : Finite.Protected L)
    (D : Bool → Mode → Mode → 𝓢(Points 2,ℂ) → ℂ) :
    (∃ T, ∀ s i j f, Tendsto
      (fun r => correlations (retuneBoth L T) (canonical s) r i j f) atTop (𝓝 (D s i j f))) ↔
    ∃ W : Controls, (∀ s, (W s)ᵀ = -W s) ∧
      ∀ s i j f, D s i j f = W s i j * delta f := by
  constructor
  · rintro ⟨T,ht⟩
    choose E he hv using fun s =>
      (((programmed hl hp T).sector s).pointwise (D s)).mp (ht s)
    obtain ⟨W,hw,hh⟩ := (exact_range hl hp E).mp ⟨T,he⟩
    exact ⟨W,hw,fun s i j f => by rw [← hv,hh]; rfl⟩
  rintro ⟨W,hw,he⟩
  let E (s : Bool) := Matrix.of fun i j => W s i j • delta
  obtain ⟨T,ht⟩ := (exact_range hl hp E).mpr ⟨W,hw,fun _ _ _ => rfl⟩
  exact ⟨T,fun s => (((programmed hl hp T).sector s).pointwise _).mpr
    ⟨E s,ht s,fun i j f => (he s i j f).symm⟩⟩

end ChargeLimit.Plaquette
