import HeldUpper

/-!
# Ordered multiplication in the two commuting square-zero source variables
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}

structure JetWord (n : ℕ) where
  empty : WordSum n
  left : WordSum n
  right : WordSum n
  both : WordSum n

def JetWord.cost (z : JetWord n) :=
  wordCost 1 z.empty + wordCost 1 z.left + wordCost 1 z.right + wordCost 1 z.both

def JetWord.plus (z w : JetWord n) : JetWord n :=
  ⟨z.empty ++ w.empty,z.left ++ w.left,z.right ++ w.right,z.both ++ w.both⟩

def JetWord.times (z w : JetWord n) : JetWord n :=
  ⟨wordTimes z.empty w.empty,
    wordTimes z.left w.empty ++ wordTimes z.empty w.left,
    wordTimes z.right w.empty ++ wordTimes z.empty w.right,
    wordTimes z.both w.empty ++ wordTimes z.left w.right ++
      wordTimes z.right w.left ++ wordTimes z.empty w.both⟩

def JetWord.scale (z : JetWord n) (c : ℂ) : JetWord n :=
  ⟨wordScale c z.empty,wordScale c z.left,wordScale c z.right,wordScale c z.both⟩

def jetZero (n : ℕ) : JetWord n := ⟨[],[],[],[]⟩
def jetOne (n : ℕ) : JetWord n := ⟨wordUnit n,[],[],[]⟩

theorem jet_zero_price : (jetZero n).cost = 0 := by simp [jetZero,JetWord.cost,wordCost]

theorem jet_one_price : (jetOne n).cost = 1 := by
  simp [jetOne,JetWord.cost,wordCost_unit,show wordCost (n:=n) 1 [] = 0 from rfl]

theorem jet_positive (z : JetWord n) : 0 ≤ z.cost :=
  add_nonneg (add_nonneg (add_nonneg (wordCost_pos zero_le_one _) (wordCost_pos zero_le_one _))
    (wordCost_pos zero_le_one _)) (wordCost_pos zero_le_one _)

theorem jet_both (z : JetWord n) : wordCost 1 z.both ≤ z.cost :=
  le_add_of_nonneg_left (add_nonneg
    (add_nonneg (wordCost_pos zero_le_one _) (wordCost_pos zero_le_one _)) (wordCost_pos zero_le_one _))

theorem jet_add (z w : JetWord n) : (z.plus w).cost = z.cost+w.cost := by
  simp only [JetWord.plus,JetWord.cost,wordCost_append]
  ring

theorem jet_scale (z : JetWord n) (c : ℂ) : (z.scale c).cost = ‖c‖ * z.cost := by
  simp only [JetWord.scale,JetWord.cost,scale_cost,mul_add]

theorem jet_product (z w : JetWord n) : (z.times w).cost ≤ z.cost*w.cost := by
  simp only [JetWord.times,JetWord.cost,wordCost_append,wordCost_mul]
  have h (P Q : WordSum n) := mul_nonneg (wordCost_pos zero_le_one P) (wordCost_pos zero_le_one Q)
  linarith only [h z.both w.both,h z.both w.left,h z.both w.right,
    h z.left w.both,h z.right w.both,h z.left w.left,h z.right w.right]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.jet_zero_price
#print axioms XuGap.MagneticGrid.jet_one_price
#print axioms XuGap.MagneticGrid.jet_positive
#print axioms XuGap.MagneticGrid.jet_both
#print axioms XuGap.MagneticGrid.jet_add
#print axioms XuGap.MagneticGrid.jet_scale
#print axioms XuGap.MagneticGrid.jet_product
