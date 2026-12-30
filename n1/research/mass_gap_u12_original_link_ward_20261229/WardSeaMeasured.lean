import XuGap.WardSeaWick
import XuGap.WardSeaHit

/-!
# The measured Pfaffian on one actual sea

Each pair contains the raw inverse between the shifted rows, both
mixed unit terms and the prescribed birth. A coincident row can carry
different corrections at different positions of the word.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m) {I : Type} (f r : I → Test (Slot n)) (b : I → I → ℂ)

def response (m : ℝ) (i : I) : Acting (Slot n) :=
  -remove (inverseRow U m (r i)) + remove (f i ᵥ* charge)

def direct (m : ℝ) (i j : I) : ℂ :=
  uncut U m (r i) (r j) + chargePair charge (f i) (r j)

def contacts (i j : I) : ℂ :=
  chargePair charge (f i) (r j) + chargePair charge (r i) (f j) + b i j

theorem response_stop (m : ℝ) (i : I) : response U f r m i 1 = 0 := by
  simp only [response,LinearMap.add_apply,LinearMap.neg_apply,remove_empty,neg_zero,add_zero]

theorem response_cross (m : ℝ) (i j : I) (x : Bra (Slot n)) :
    response U f r m i ((fieldFrame n).entry f r j x) =
      direct U f r m i j • x - (fieldFrame n).entry f r j (response U f r m i x) := by
  rw [direct, chargePair_skew charge_transpose (f i)]
  simp only [response,LinearMap.add_apply,LinearMap.neg_apply,entry_apply,
    map_add,map_neg,remove_raw,uncut,add_smul,
    chargePair,neg_smul]
  rw [remove_anti (inverseRow U m (r i)) (f j ᵥ* charge),remove_anti (f i ᵥ* charge) (f j ᵥ* charge)]
  abel

include ha hm

theorem response_read (i : I) (x : Bra (Slot n)) :
    fieldKet U m ((fieldFrame n).entry f r i x) =
      fieldKet U m (response U f r m i x) := by
  simp only [entry_apply,response,LinearMap.add_apply,LinearMap.neg_apply,
    map_add,map_neg,inverseRow_read U ha hm]

theorem measured_contractions :
    Contractions ((fieldFrame n).entry f r) (response U f r m)
      (direct U f r m) (fieldKet U m) 1 where
  read := response_read U ha hm f r
  cross := response_cross U f r m
  stop := response_stop U f r m

theorem packet_read (l : List I) :
    fieldKet U m (packet ((fieldFrame n).entry f r) b l 1) =
      vacuum U m * pairs (fun i j => direct U f r m i j + b i j) l := by
  rw [(measured_contractions U ha hm f r).full,field_empty]

theorem measured_read (l : List I) :
    fieldKet U m ((fieldFrame n).observe f r b 1 l) =
      reversal ℂ l.length *
        (vacuum U m * pairs (fun i j => uncut U m (r i) (r j) + contacts f r b i j) l) := by
  rw [Frame.observe,Frame.ordered_packet,map_smul,smul_eq_mul,packet_read U ha hm]
  have e : (fun i j => direct U f r m i j + (fieldFrame n).joint f r b i j) =
      fun i j => uncut U m (r i) (r j) + contacts f r b i j := by
    funext i j
    simp only [direct,Frame.joint,fieldFrame,contacts,add_assoc]
  rw [e]

#print axioms XuGap.Measured.Sea.response
#print axioms XuGap.Measured.Sea.direct
#print axioms XuGap.Measured.Sea.contacts
#print axioms XuGap.Measured.Sea.response_stop
#print axioms XuGap.Measured.Sea.response_cross
#print axioms XuGap.Measured.Sea.response_read
#print axioms XuGap.Measured.Sea.measured_contractions
#print axioms XuGap.Measured.Sea.packet_read
#print axioms XuGap.Measured.Sea.measured_read

end XuGap.Measured.Sea
