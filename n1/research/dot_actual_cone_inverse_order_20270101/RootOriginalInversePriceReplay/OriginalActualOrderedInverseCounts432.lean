import OriginalActualOrderedInverseWords432
import Mathlib.Tactic
/-! Every actual ordered inverse word contains all marked derivatives
once, no unmarked precision token, and one extra inverse. These are the
literal t and resolvent-power factors of (10.21). -/
namespace XuGap.OriginalActualOrderedInverseCounts432
open OriginalActualOrderedInverseWords432
variable {M:Type*}
def countInv : Word M→ℕ
  | []=>0
  | Piece.inverse::w=>1+countInv w
  | Piece.precision _::w=>countInv w

def countA : Word M→ℕ
  | []=>0
  | Piece.inverse::w=>countA w
  | Piece.precision _::w=>1+countA w

def markCount : Word M→ℕ
  | []=>0
  | Piece.inverse::w=>markCount w
  | Piece.precision l::w=>l.length+markCount w

def goodWord : Word M→Prop
  | []=>True
  | Piece.inverse::w=>goodWord w
  | Piece.precision l::w=>l≠[] ∧ goodWord w

theorem strikeWord_counts (a:M)(w:Word M)(p:Bool×Word M)(hp:p∈strikeWord a w):
    markCount p.2=markCount w+1 ∧
    (countInv p.2=countInv w ∧ countA p.2=countA w ∨
      countInv p.2=countInv w+1 ∧ countA p.2=countA w+1):=by
  induction w generalizing p with
  | nil=>simp [strikeWord] at hp
  | cons q w ih=>
    cases q with
    | inverse=>
      simp only [strikeWord,strikePiece,List.cons_append,List.nil_append,List.mem_cons] at hp
      rcases hp with rfl|hp
      · simp [markCount,countA,countInv]
        omega
      · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hp
        rcases ih z hz with ⟨hm,hi|hi⟩
        · simp [markCount,countA,countInv,hm,hi.1,hi.2]
        · simp [markCount,countA,countInv,hm,hi.1,hi.2]
          omega
    | precision l=>
      simp only [strikeWord,strikePiece,List.cons_append,List.nil_append,List.mem_cons] at hp
      rcases hp with rfl|hp
      · simp [markCount,countA,countInv]
        omega
      · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hp
        rcases ih z hz with ⟨hm,hi|hi⟩
        · simp [markCount,countA,countInv,hm,hi.1,hi.2]
          omega
        · simp [markCount,countA,countInv,hm,hi.1,hi.2]
          omega

theorem strikeWord_good (a:M)(w:Word M)(hw:goodWord w)(p:Bool×Word M)(hp:p∈strikeWord a w):
    goodWord p.2:=by
  induction w generalizing p with
  | nil=>simp [strikeWord] at hp
  | cons q w ih=>
    cases q with
    | inverse=>
      simp only [strikeWord,strikePiece,List.cons_append,List.nil_append,List.mem_cons] at hp
      rcases hp with rfl|hp
      · simpa [goodWord] using hw
      · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hp
        exact ih hw z hz
    | precision l=>
      simp only [strikeWord,strikePiece,List.cons_append,List.nil_append,List.mem_cons] at hp
      rcases hp with rfl|hp
      · simpa [goodWord] using hw.2
      · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hp
        exact ⟨hw.1,ih hw.2 z hz⟩

theorem goodWord_countA (w:Word M)(h:goodWord w):
    countA w≤markCount w ∧ (countA w=0→markCount w=0):=by
  induction w with
  | nil=>simp [countA,markCount]
  | cons p w ih=>
    cases p with
    | inverse=>exact ih h
    | precision l=>
      simp only [goodWord] at h
      have hl:0<l.length:=List.length_pos_iff.mpr h.1
      have hh:=ih h.2
      simp only [countA,markCount]
      omega

theorem actual_inverse_word_counts (l:List M)(p:Bool×Word M)(hp:p∈inverseWords l):
    goodWord p.2 ∧ markCount p.2=l.length ∧ countInv p.2=countA p.2+1:=by
  induction l generalizing p with
  | nil=>
    have hz:p=(true,[Piece.inverse]):=by simpa [inverseWords] using hp
    subst p
    simp [goodWord,markCount,countA,countInv]
  | cons a l ih=>
    obtain ⟨q,hq,h⟩:=List.mem_flatMap.mp hp
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp h
    obtain ⟨hg,hm,hi⟩:=ih q hq
    obtain ⟨hmark,hcount⟩:=strikeWord_counts a q.2 z hz
    have hgood:=strikeWord_good a q.2 hg z hz
    refine ⟨hgood,by simp [hmark,hm],?_⟩
    change countInv z.2=countA z.2+1
    rcases hcount with hcount|hcount <;> omega

theorem actual_positive_inverse_word_power (l:List M)(hl:l≠[])(p:Bool×Word M)(hp:p∈inverseWords l):
    1≤countA p.2 ∧ countA p.2≤l.length ∧ countInv p.2=countA p.2+1:=by
  obtain ⟨hg,hm,hi⟩:=actual_inverse_word_counts l p hp
  have hc:=goodWord_countA _ hg
  have hlen:0<l.length:=List.length_pos_iff.mpr hl
  exact ⟨by omega,by omega,hi⟩

end XuGap.OriginalActualOrderedInverseCounts432
#print axioms XuGap.OriginalActualOrderedInverseCounts432.strikeWord_counts
#print axioms XuGap.OriginalActualOrderedInverseCounts432.strikeWord_good
#print axioms XuGap.OriginalActualOrderedInverseCounts432.goodWord_countA
#print axioms XuGap.OriginalActualOrderedInverseCounts432.actual_inverse_word_counts
#print axioms XuGap.OriginalActualOrderedInverseCounts432.actual_positive_inverse_word_power
