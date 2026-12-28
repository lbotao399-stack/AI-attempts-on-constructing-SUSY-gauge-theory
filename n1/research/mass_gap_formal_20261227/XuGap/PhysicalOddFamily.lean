import XuGap.BoostOddPoint
import XuGap.PhysicalTimelike
import XuGap.FieldShell

/-!
# The shell family from the uncompressed boost law of the odd field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : WeylPair) (hu : spinRay u 0 = 1) (he : 0 < E)

section
variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {A B : ℝ → Momentum → H →L[ℂ] H} {K T : ℝ}

def OddBoost.enlarge {C : Momentum → H →L[ℂ] H}
    (b : OddBoost E j K C) (h : K ≤ T) : OddBoost E j T C where
  frame := { b.frame with constant := b.frame.constant.trans h }
  push := b.push
  contract := b.contract
  mixed := b.mixed
  base := b.base
  orbit := b.orbit
  cov := b.cov

def OddShellFamily.enlarge (b : OddShellFamily P Ω j K A) (h : K ≤ T) :
    OddShellFamily P Ω j T A where
  regular := b.regular
  frame e he hu := (b.frame e he hu).enlarge h
  interior := b.interior

def OddShellFamily.replace (b : OddShellFamily P Ω j K A)
    (h : ∀ e, 0 < e → e ≤ 1 → ∀ x, A e x = B e x) :
    OddShellFamily P Ω j K B where
  regular e he hu := (funext (h e he hu)) ▸ b.regular e he hu
  frame e he hu := (funext (h e he hu)) ▸ b.frame e he hu
  interior := {
    frame := b.interior.frame
    boost := b.interior.boost
    cov := fun e he hu => by rw [← h e he hu]; exact b.interior.cov e he hu
    U := b.interior.U
    move := fun e he hu x => by
      rw [← h e he hu,← h e he hu]; exact b.interior.move e he hu x
  }
end

variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

def ContinuumSector.OddWeight (X : ContinuumSector S L ι) (i : ι) (j : ℝ) : Prop :=
  ∃ k, X.fields.parity k = true ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
    ∃ (g : L) (R : Spatial ≃ₗᵢ[ℝ] Spatial), X.action.Adapted g e R ∧ X.BoostWeight g e j i k

include hc in
theorem ContinuumSector.OddWeight.family (h : X.OddWeight i j) :
    ∃ K, Nonempty (OddShellFamily S.interiorCut (X.fields.vacuum : H) j K
      (fun e x => S.fullShift e x (originOp (X.fields.form i) e))) := by
  obtain ⟨k,hk,a⟩ := h
  obtain ⟨f,hf⟩ := exists_short_time 1 zero_le_one
  have b (e : ℝ) (he : 0 < e) (hu : e ≤ 1) : Nonempty
      (OddBoost e j (X.oddCost unitScale k f)
        (fun x => S.fullShift e x (originOp (X.fields.form i) e))) := by
    obtain ⟨_,_,ha,hw⟩ := a e he hu
    exact hw.realize ha he hu hk f hf
  exact ⟨_,⟨{
    regular := fun _ he _ => S.full_regular he.le _
    frame := fun e he hu => (b e he hu).some
    interior := (ContinuumSector.timelike_odd hc a hk).some
  }⟩⟩

#print axioms XuGap.ContinuumSector.OddWeight.family

end XuGap
