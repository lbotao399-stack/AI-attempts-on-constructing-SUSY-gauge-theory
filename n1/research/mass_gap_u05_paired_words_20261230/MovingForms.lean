import PairedWords.LinkPlane

/-! At each cutoff compose the ordered multilinear form with an exact translation of each test profile. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}

def slide (v : E4) : Test →L[ℂ] Test :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun x : E4 => x-v)
    (HasTemperateGrowth.id.sub (HasTemperateGrowth.const v))
    (Isometry.antilipschitz (fun x y => by
      change edist (x-v) (y-v) = edist x y
      simp))

theorem slide_eq (v : E4) (f : Test) : slide v f = shiftT v f := SchwartzMap.ext (fun _ => rfl)

theorem slide_inv (v : E4) (f : Test) : slide v (shiftT (-v) f) = f := by
  ext x
  change f (x - v - -v) = f x
  rw [sub_neg_eq_add,sub_add_cancel]

variable {D : Notes tr} (h : Conventions D) (i N : ℕ) (V : Fin k → Label)

def moving (v : E4) : Forms k :=
  (readingForm D i N V h).compLinearMap (fun _ => (slide v).toLinearMap)

theorem moving_cont (hz : ∀ j, Continuous (D.z i N (V j))) (v : E4) :
    Continuous (moving h i N V v) :=
  (continuous_form D i N V h hz).comp (continuous_pi fun j =>
    (slide v).continuous.comp (continuous_apply j))

theorem moving_at (v : E4) (f : Fin k → Test) :
    moving h i N V v f = wordO D.R D.z i N (shiftList v (wordAt V f)) := by
  change readingForm D i N V h (fun j => slide v (f j)) = _
  simp only [form_word,slide_eq,shiftList,wordAt,List.map_ofFn]
  rfl

theorem moving_at_back (v : E4) (f : Fin k → Test) :
    moving h i N V v (fun j => shiftT (-v) (f j)) = wordO D.R D.z i N (wordAt V f) := by
  change readingForm D i N V h (fun j => slide v (shiftT (-v) (f j))) = _
  simp only [slide_inv,form_word]

#print axioms PairedWords.slide
#print axioms PairedWords.slide_eq
#print axioms PairedWords.slide_inv
#print axioms PairedWords.moving
#print axioms PairedWords.moving_cont
#print axioms PairedWords.moving_at
#print axioms PairedWords.moving_at_back

end PairedWords
end
