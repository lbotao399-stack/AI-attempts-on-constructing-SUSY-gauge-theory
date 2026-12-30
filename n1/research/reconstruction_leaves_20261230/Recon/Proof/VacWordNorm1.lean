import Recon.Proof.VacTools
import Recon.Proof.FarCommute
/-! For `WordNorm`: two words at spacelike distance commute or anticommute, by their parities. -/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi

namespace Recon.Vac.WN
variable {T : Theory}

/-- The sign of the exchange of words with parities `b`, `c`. -/
def sg (b c : Bool) : ℂ := if b && c then -1 else 1

theorem field_field (hL : Locality T) {b c : Bool} {V W : T.L} (hV : T.par V = sg b true • V) (hW : T.par W = sg c true • W) {f g : Test}
    (h : Spacelike f g) : T.field V f * T.field W g = sg b c • (T.field W g * T.field V f) := by
  cases b
  · rw [hL.local_even V W (by simpa [sg] using hV) f g h]; simp [sg]
  cases c
  · rw [← hL.local_even W V (by simpa [sg] using hW) g f (Recon.Cen.Far.spacelike_symm h)]; simp [sg]
  · rw [hL.local_odd V W (by simpa [sg] using hV) (by simpa [sg] using hW) f g h]
    ext v; simp [sg]

theorem field_word (hL : Locality T) {b c : Bool} {V : T.L} (hV : T.par V = sg b true • V) {f : Test} {l : Word T.L} (hl : Parity T c l)
    (h : ∀ q ∈ l, Spacelike f q.2) : T.field V f * wop T l = sg b c • (wop T l * T.field V f) := by
  induction hl with
  | nil => simp [wop, sg]
  | @even c W g l e _ ih =>
    rw [wop_cons, ← mul_assoc, field_field hL (c := false) hV (by simpa [sg] using e) (h (W, g) (by simp)), smul_mul_assoc, mul_assoc,
      ih fun q hq => h q (by simp [hq]), mul_smul_comm, smul_smul, mul_assoc]
    congr 1
    cases b <;> cases c <;> simp [sg]
  | @odd c W g l e _ ih =>
    rw [wop_cons, ← mul_assoc, field_field hL (c := true) hV (by simpa [sg] using e) (h (W, g) (by simp)), smul_mul_assoc, mul_assoc,
      ih fun q hq => h q (by simp [hq]), mul_smul_comm, smul_smul, mul_assoc]
    congr 1
    cases b <;> cases c <;> simp [sg]

theorem word_word (hL : Locality T) {b c : Bool} {l l' : Word T.L} (hl : Parity T b l) (hl' : Parity T c l')
    (h : ∀ p ∈ l, ∀ q ∈ l', Spacelike p.2 q.2) : wop T l * wop T l' = sg b c • (wop T l' * wop T l) := by
  induction hl with
  | nil => simp [wop, sg]
  | @even b W g l e _ ih =>
    rw [wop_cons, mul_assoc, ih fun q hq => h q (by simp [hq]), mul_smul_comm, ← mul_assoc,
      field_word hL (b := false) (by simpa [sg] using e) hl' (h (W, g) (by simp)), smul_mul_assoc, smul_smul, mul_assoc]
    congr 1
    cases b <;> cases c <;> simp [sg]
  | @odd b W g l e _ ih =>
    rw [wop_cons, mul_assoc, ih fun q hq => h q (by simp [hq]), mul_smul_comm, ← mul_assoc,
      field_word hL (b := true) (by simpa [sg] using e) hl' (h (W, g) (by simp)), smul_mul_assoc, smul_smul, mul_assoc]
    congr 1
    cases b <;> cases c <;> simp [sg]

end Recon.Vac.WN
