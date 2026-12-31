import ChargeLimit.Distant
import ChargeLimit.SpinLaw

/-! Homogeneous compact polynomials and their domain adjoints. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} {r : ℝ} {p q : Bool} {A B : Op T}

def LocalPoly (A : Op T) : Prop := ∃ p r, LocalAt T 0 r p A

lemma local_adjoint (V : Kinematics T) (h : LocalAt T 0 r p A) :
    ∃ B, LocalAt T 0 r p B ∧ Adj A B := by
  induction h with
  | one => exact ⟨_,.one,Adj.one _⟩
  | zero => exact ⟨_,.zero _,Adj.zero _⟩
  | field l hf => exact ⟨_,LocalAt.dagger_field T l hf,field_adj V l _⟩
  | smul z _ ih =>
    obtain ⟨_,hB,ha⟩ := ih
    exact ⟨_,.smul _ hB,ha.smul z⟩
  | add _ _ ih ik =>
    obtain ⟨_,hB,ha⟩ := ih
    obtain ⟨_,hC,hb⟩ := ik
    exact ⟨_,.add hB hC,ha.add hb⟩
  | mul _ _ ih ik =>
    obtain ⟨_,hB,ha⟩ := ih
    obtain ⟨_,hC,hb⟩ := ik
    exact ⟨_,by rw [Bool.xor_comm]; exact .mul hC hB,ha.mul hb⟩

lemma LocalPoly.adjoint (V : Kinematics T) (h : LocalPoly A) :
    ∃ B, LocalPoly B ∧ Adj A B := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨B,hB,ha⟩ := local_adjoint V hp
  exact ⟨_,⟨_,_,hB⟩,ha⟩

lemma LocalPoly.mul (h : LocalPoly A) (k : LocalPoly B) : LocalPoly (A*B) := by
  obtain ⟨_,r,ha⟩ := h
  obtain ⟨_,s,hb⟩ := k
  exact ⟨_,max r s,.mul (ha.mono (le_max_left ..)) (hb.mono (le_max_right ..))⟩

theorem local_word (T : QuantumTheory) {w : Word} (hw : CompactWord w) :
    ∃ r, LocalAt T 0 r (grade w) (product T w) ∧
      LocalAt T 0 r (grade w) (reverseProduct T w) := by
  induction w with
  | nil => exact ⟨0,.one,.one⟩
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    obtain ⟨n,hn⟩ := supported.exists (compact_head hw)
    obtain ⟨r,hA,hB⟩ := ih (compact_tail hw)
    have hf := supported.within hn
    refine ⟨max n r,.mul ((LocalAt.field l hf).mono (le_max_left ..)) (hA.mono (le_max_right ..)),?_⟩
    have he := (hB.mono (le_max_right (n:ℝ) r)).mul ((LocalAt.dagger_field T l hf).mono
      (le_max_left (n:ℝ) r))
    rw [Bool.xor_comm] at he
    exact he

lemma local_product (T : QuantumTheory) {w : Word} (hw : CompactWord w) :
    LocalPoly (product T w) ∧ LocalPoly (reverseProduct T w) := by
  obtain ⟨r,hA,hB⟩ := local_word T hw
  exact ⟨⟨_,_,hA⟩,⟨_,_,hB⟩⟩

end ChargeLimit.Vacua
