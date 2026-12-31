import ChargeLimit.CutoffOdd

/-! The 26 independent coordinates in the article's 66-element type.
A diagonal strength is sent to a harmless placeholder of the right
parity with coefficient zero. -/
noncomputable section
open Paper
namespace ChargeLimit.Coordinates

def keep : Paper.Field → Bool
  | .bilinear _ => true
  | .strength i j _ => decide (i < j)

abbrev Label := {l : Paper.Field // keep l = true}
abbrev ArrayZ := Matrix Label Label ℂ

theorem card_field : Fintype.card Paper.Field = 66 := by decide
theorem card_label : Fintype.card Label = 26 := by decide

def pick : Paper.Field → Label
  | .bilinear u => ⟨.bilinear u,rfl⟩
  | .strength i j α =>
    if h : i < j then ⟨.strength i j α,by simp [keep,h]⟩
    else if h : j < i then ⟨.strength j i α,by simp [keep,h]⟩
    else ⟨.strength 0 1 α,rfl⟩

def orient : Paper.Field → ℂ
  | .bilinear _ => 1
  | .strength i j _ => if i < j then 1 else if j < i then -1 else 0

@[simp] lemma pick_label (a : Label) : pick a.val = a := by
  rcases a with ⟨l,h⟩
  cases l with
  | bilinear => rfl
  | strength i j α =>
    have he : i < j := by simpa [keep] using h
    simp [pick,he]

@[simp] lemma orient_label (a : Label) : orient a.val = 1 := by
  rcases a with ⟨l,h⟩
  cases l with
  | bilinear => rfl
  | strength i j α =>
    have he : i < j := by simpa [keep] using h
    simp [orient,he]

lemma pick_parity (l : Paper.Field) : (pick l).val.fermionic ↔ l.fermionic := by
  cases l
  · rfl
  simp only [pick]
  split
  · rfl
  split <;> rfl

lemma time_orient (l : Paper.Field) :
    orient l * timeFactor l = orient l * timeFactor (pick l).val := by
  cases l
  · rfl
  simp only [pick,orient]
  split
  · rfl
  split
  · simp [timeFactor,mul_comm]
  · simp

variable {k : ℕ}

def primary (l : Fin k → Paper.Field) (i : Fin k) : Paper.Field := (pick (l i)).val

def coeff (l : Fin k → Paper.Field) : ℂ := ∏ i, orient (l i)

lemma coeff_factor (l : Fin k → Paper.Field) :
    coeff l * Ordered.factor l = coeff l * Ordered.factor (primary l) := by
  simp only [coeff,Ordered.factor,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => time_orient _

end ChargeLimit.Coordinates
