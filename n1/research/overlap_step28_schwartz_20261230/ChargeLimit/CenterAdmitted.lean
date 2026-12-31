import ChargeLimit.CenterLink

/-! Bounded measurable extensions from the admitted set suffice for
all cross terms. The definition carries no inverse determinant. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

open scoped Matrix.Norms.L2Operator

def Admitted (Y : Mark N) := ∃ Z : Mark N, Tame Z ∧
  ∀ U, Regular (fermionLinks U) → Z U = Y U

variable {Y Z : Mark N}

lemma of_tame (h : Tame Y) : Admitted Y := ⟨Y,h,fun _ _ => rfl⟩

namespace Admitted

lemma map (h : Admitted Y) (L : Grassmann N →ₗ[ℂ] Grassmann N) :
    Admitted (fun U => L (Y U)) := by
  obtain ⟨B,hb,he⟩ := h
  exact ⟨_,hb.map L,fun U hu => congrArg L (he U hu)⟩

lemma add (h : Admitted Y) (k : Admitted Z) : Admitted (fun U => Y U + Z U) := by
  obtain ⟨B,hb,he⟩ := h
  obtain ⟨D,hd,hh⟩ := k
  exact ⟨_,hb.add hd,fun U hu => by rw [he U hu,hh U hu]⟩

lemma scale (h : Admitted Y) (z : ℂ) : Admitted (fun U => z • Y U) :=
  h.map (z • LinearMap.id)

lemma sum {ι : Type*} (s : Finset ι) {F : ι → Mark N} (h : ∀ i, Admitted (F i)) :
    Admitted fun U => ∑ i ∈ s, F i U := by
  unfold Admitted at h
  choose B hb he using h
  exact ⟨_,Tame.sum s hb,fun U hu => Finset.sum_congr rfl fun i _ => he i U hu⟩

lemma factor (h : Admitted Y) {f : GaugeField (N*2) → ℂ} (hf : Tame f) :
    Admitted (fun U => f U • Y U) := by
  obtain ⟨B,hb,he⟩ := h
  exact ⟨_,hb.smul (tame_scalar hf).1 (tame_scalar hf).2,
    fun U hu => by rw [he U hu]⟩

lemma entry (h : Admitted Y) {F : GaugeField (N*2) → FieldOp N}
    (hf : ContinuousOn F {U | Regular (fermionLinks U)}) (i j : Component N) :
    Admitted (fun U => F U i j • Y U) := by
  obtain ⟨B,hb,he⟩ := h
  obtain ⟨m,b⟩ := masked_entry hf i j
  exact ⟨_,hb.smul m b,fun U hu => by rw [he U hu,masked_eq _ hu]⟩

end Admitted

end ChargeLimit.Center
