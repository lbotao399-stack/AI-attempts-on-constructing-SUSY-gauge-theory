import JetGas

/-!
# The same empty coefficient and tags before and after adding the two sources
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

theorem jet_empty_power (z : JetWord n) (k : ℕ) : (jetPower z k).empty = wordPower z.empty k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [jetPower,JetWord.times,ih,wordPower]

theorem jet_empty_series (z : JetWord n) (k : ℕ) : (jetSeries z k).empty = fullSeries z.empty k := by
  induction k with
  | zero => simp [jetSeries,fullSeries,extraSeries,jetOne]
  | succ k ih =>
    simp only [jetSeries,JetWord.plus,JetWord.scale,ih,jet_empty_power,fullSeries,
      extraSeries,List.append_assoc]

theorem jet_empty_pack {ι : Type} (t : ι → JetWord n) (l : List ι) (ok : List ι → Bool) :
    (jetPack t l ok).empty = pack (fun i => (t i).empty) l ok := by
  induction l generalizing ok with
  | nil =>
    simp only [jetPack,pack]
    split <;> rfl
  | cons i l ih => simp only [jetPack,pack,JetWord.plus,JetWord.times,ih]

structure TaggedJet (n : ℕ) extends Tagged n where
  series : JetWord n
  gas : ι → JetWord n
  same : series.empty = regular
  unmarked : ∀ i, (gas i).empty = term i

def TaggedJet.words (t : TaggedJet n) (k : ℕ) :=
  (jetSeries t.series k).times (jetPack t.gas t.members t.ok)

def TaggedJet.insert (t : TaggedJet n) (k : ℕ) (P : WordSum n) :=
  t.scalar • plainAction t.A P (plainAction basicLetter (fullSeries t.graph k) t.base)

theorem jet_empty_vector (t : TaggedJet n) (k : ℕ) :
    t.insert k (t.words k).empty = t.vector k := by
  simp only [TaggedJet.insert,TaggedJet.words,JetWord.times,jet_empty_series,t.same,
    jet_empty_pack,t.unmarked]
  rfl

def TaggedJet.fullCost (t : TaggedJet n) :=
  t.exponent + ((t.series.cost + jetHits t.gas t.members) + wordCost 1 t.graph)

theorem jet_vector (t : TaggedJet n) (k : ℕ) :
    ‖t.insert k (t.words k).both‖ ≤ Real.exp t.fullCost := by
  rw [TaggedJet.insert,norm_smul,TaggedJet.fullCost,Real.exp_add]
  refine mul_le_mul t.scale ?_ (norm_nonneg _) (Real.exp_pos _).le
  rw [Real.exp_add]
  refine (plain_bound t.letters_ok _ _).trans (mul_le_mul (jet_gas _ _ _ _ _)
    ?_ (norm_nonneg _) (Real.exp_pos _).le)
  have b := (plain_bound (basic_bounded n) (fullSeries t.graph k) t.base).trans
    (mul_le_mul (full_bound _ _) t.bounded (norm_nonneg _) (Real.exp_pos _).le)
  rwa [mul_one] at b

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.jet_empty_power
#print axioms XuGap.MagneticGrid.jet_empty_series
#print axioms XuGap.MagneticGrid.jet_empty_pack
#print axioms XuGap.MagneticGrid.jet_empty_vector
#print axioms XuGap.MagneticGrid.jet_vector
