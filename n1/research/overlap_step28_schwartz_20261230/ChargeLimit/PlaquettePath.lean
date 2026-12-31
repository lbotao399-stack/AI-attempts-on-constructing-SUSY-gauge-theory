import ChargeLimit.PlaquetteMixed
import ChargeLimit.ContactObstruct

/-! The chiral pair sector along the original regulator sequence,
without a bound on the renormalizations or the gauge coupling. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

open Ordered
open scoped SchwartzMap

variable {ι : Type} {s : Bool} {L : Regulators} {out : ι → Paper.Field}

structure Sector (L : Regulators) (s : Bool) (out : ι → Paper.Field) : Prop
    extends Protected atTop L.N L.a L.c where
  supported : ∀ᶠ r in atTop, ∀ i, Chiral (L.Z r) (out i) s

def amplitudes (L : Regulators) (s : Bool) (out : ι → Paper.Field)
    (r : ℕ) : Matrix ι ι ℂ :=
  coefficient (L.N r) (L.a r) (L.β r) L.c (L.Z r) s out

def correlations (L : Regulators) (out : ι → Paper.Field)
    (r : ℕ) : Matrix ι ι Contact.Dual :=
  Matrix.of fun i j => L.functional ![out i,out j] r

def finitePart (L : Regulators) (out : ι → Paper.Field)
    (B : ℕ → Matrix ι ι ℂ) (r : ℕ) : Matrix ι ι Contact.Dual :=
  Matrix.of fun i j => correlations L out r i j - B r i j • delta

def polynomial (L : Regulators) (B : ℕ → Matrix ι ι ℂ) : Prop :=
  ∀ i j, Moderate atTop L.N L.a (fun r => B r i j)

theorem Sector.exact (h : Sector L s out) (i j : ι) :
    Exact atTop L.N L.a (fun r => correlations L out r i j)
      (fun r => amplitudes L s out r i j) := by
  filter_upwards [h.window,h.supported] with r hr hs
  intro f
  exact mixed_formula (out:=out) h.cutoff hr (L.a r) (L.β r) (hs i) (hs j) f

lemma entries {E : Type} [TopologicalSpace E] {G : ℕ → Matrix ι ι E}
    {D : Matrix ι ι E} :
    Tendsto G atTop (𝓝 D) ↔ ∀ i j, Tendsto (fun r => G r i j) atTop (𝓝 (D i j)) := by
  have hp (g : ℕ → ι → ι → E) (d : ι → ι → E) :
      Tendsto g atTop (𝓝 d) ↔ ∀ i j, Tendsto (fun r => g r i j) atTop (𝓝 (d i j)) := by
    simp only [tendsto_pi_nhds]
  exact hp G D

theorem Sector.admits (h : Sector L s out) :
    (∃ B, ∀ i j f, CauchySeq fun r => finitePart L out B r i j f) ↔
      polynomial L (amplitudes L s out) := by
  constructor
  · rintro ⟨B,hb⟩ i j
    exact ((h.exact i j).admits h.toScaling).mp ⟨fun r => B r i j,hb i j⟩
  intro ha
  refine ⟨amplitudes L s out,fun i j => ?_⟩
  exact ((h.exact i j).cauchy_iff h.toScaling _).mpr ⟨ha i j,by simp [cauchySeq_const]⟩

end ChargeLimit.Plaquette
