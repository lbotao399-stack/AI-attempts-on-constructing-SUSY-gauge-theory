import ChargeLimit.WardOneSided
import ChargeLimit.HeatDetermination

/-! The contracted divergence is locally linear in the joint
test on each chamber where the given data are locally linear. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
variable {A : ℕ → Coefficients}
open LineDeriv

def localDiff (n : ℕ) (v : Points k) : localTests k n →L[ℂ] localTests k n :=
  ((lineDerivOpCLM ℂ 𝓢(Points k,ℂ) v).domRestrict (localTests k n)).codRestrict
    (localTests k n) fun φ => local_support.mpr
      ((SchwartzMap.tsupport_lineDerivOp_subset v φ.val).trans (local_support.mp φ.property))

def atSlot (D : Data) (C : Coefficients) (α : Fin 4) (l : Fin k → Paper.Field)
    (j : Fin k) (q : 𝓢(Points k,ℂ)) :=
  ∑ μ, ∑ b, C μ α b * D.get (Function.update l j b) (diff (axis j μ) q)

lemma div_local (h : LocalLinear D) (C : Coefficients) (α : Fin 4) (l : Fin k → Paper.Field)
    (j : Fin k) (n : ℕ) : ∃ F : LocalMap k n, ∀ q, atSlot D C α l j q.val = F q := by
  choose G hg using fun b : Paper.Field => h (Function.update l j b) n
  refine ⟨∑ μ, ∑ b, C μ α b • (G b).comp (localDiff n (axis j μ)),fun q => ?_⟩
  simp only [atSlot,sum_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun b _ => ?_
  exact congrArg (C μ α b * ·) (hg b (localDiff n (axis j μ) q))

def slotData (D : Data) (C : Coefficients) (α : Fin 4) (i : ℕ) : Data where
  get {k} l q := if h : i < k then atSlot D C α l ⟨i,h⟩ q else 0

lemma slot_local (h : LocalLinear D) (C : Coefficients) (α : Fin 4) (i : ℕ) :
    LocalLinear (slotData D C α i) := by
  intro k l n
  by_cases hi : i < k
  · simp only [slotData,dif_pos hi]
    exact div_local h C α l ⟨i,hi⟩ n
  exact ⟨0,fun _ => dif_neg hi⟩

lemma joint_zero (h : LocalLinear D) (C : Coefficients) (α : Fin 4) (l : Fin k → Paper.Field)
    (j : Fin k) (hp : ∀ f : Fin k → Test, Heat.Mask f → atSlot D C α l j (packetTest f) = 0)
    (q : 𝓢(Points k,ℂ)) (hq : TimeOrdered q) : atSlot D C α l j q = 0 := by
  let Z : Data := ⟨fun _ _ => 0⟩
  have hz : LocalLinear Z := fun _ _ => ⟨0,fun _ => rfl⟩
  have he : Heat.BoxReads (slotData D C α j.val) Z l := by
    intro f hf
    simp only [slotData,dif_pos j.isLt]
    exact hp f hf
  simpa only [slotData,dif_pos j.isLt,Z] using he.all (slot_local h C α j.val) hz q hq

lemma last_slot (D : Data) (C : Coefficients) (α : Fin 4) (l : Fin k → Paper.Field)
    (q : 𝓢(Points (k+1),ℂ)) :
    atSlot D C α (append l (.bilinear true)) (Fin.last k) q = divergenceTest D C α l q := by
  have he (b : Paper.Field) :
      Function.update (append l (.bilinear true)) (Fin.last k) b = append l b := by
    funext i
    cases i using Fin.lastCases with
    | last => simp
    | cast _ => simp
  simp only [atSlot,he,divergenceTest]

end ChargeLimit.LatticeWard
