import SelectedSector.WordPolynomial

/-! The same compact words as in the two-site products. In particular
the curl reverses the fields in its first pair only. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {W : Type}
    (F : ContinuumFields S.resolution (Bool × W))

abbrev Lists (F : ContinuumFields S.resolution (Bool × W)) :=
  ℝ → ∀ σ : ℝ, 0 < σ → ℕ → PolynomialWords F

def represents (q : Lists F) (A : EnergyPair.Probes S) : Prop :=
  ∀ l σ (h : 0 < σ) j, exactWords (q l σ h j) (A l σ h j)

variable (x : Spatial) (s a v b : W)

def rayList : Lists F :=
  fun l _ h => orderedList F h s a (Real.exp l • x) (Real.exp l • (-x))

def alternatingList : Lists F :=
  fun l σ h j => rayList F x v s l σ h j + (-1:ℂ) • rayList F x s v l σ h j

def gradientList : Lists F :=
  fun l σ h j => (Real.exp l:ℂ) • alternatingList F x s v l σ h j

def currentList : Lists F :=
  fun l σ h j => rayList F x a s l σ h j + rayList F x s a l σ h j

def curlList : Lists F :=
  fun l σ h j => (Real.exp l:ℂ) •
    (alternatingList F x s b l σ h j + currentList F x a v l σ h j)

theorem rayList.exact : represents F (rayList F x s a) (rayPair F x s a) :=
  fun _ _ h j => orderedList.exact F h _ _ _ _ j

theorem alternatingList.exact : represents F (alternatingList F x s v) (alternating F x s v) :=
  fun l σ h j => (rayList.exact F x v s l σ h j).plus
    ((rayList.exact F x s v l σ h j).scale (-1))

theorem gradientList.exact : represents F (gradientList F x s v) (gradientProbe F x s v) :=
  fun l σ h j => (alternatingList.exact F x s v l σ h j).scale (Real.exp l)

theorem currentList.exact : represents F (currentList F x s a) (currentProbe F x s a) :=
  fun l σ h j => (rayList.exact F x a s l σ h j).plus (rayList.exact F x s a l σ h j)

theorem curlList.exact : represents F (curlList F x s a v b) (curlProbe F x s a v b) :=
  fun l σ h j => ((alternatingList.exact F x s b l σ h j).plus
    (currentList.exact F x a v l σ h j)).scale (Real.exp l)

def differenceList (q : Lists F) (w : ℝ → W) (t : ℝ) {σ : ℝ} (h : 0 < σ) (j : ℕ) :=
  q (-t) σ h j + (-1:ℂ) • originList F h (w t) j

theorem represents.difference {q : Lists F} {A : EnergyPair.Probes S} (u : represents F q A)
    (w : ℝ → W) (t : ℝ) {σ : ℝ} (h : 0 < σ) (j : ℕ) :
    exactWords (differenceList F q w t h j) (differenceProbe F A w t h j) :=
  (u (-t) σ h j).plus ((originList.exact F h (w t) j).scale (-1))

#print axioms XuGap.SelectedSector.Lists
#print axioms XuGap.SelectedSector.represents
#print axioms XuGap.SelectedSector.rayList
#print axioms XuGap.SelectedSector.alternatingList
#print axioms XuGap.SelectedSector.gradientList
#print axioms XuGap.SelectedSector.currentList
#print axioms XuGap.SelectedSector.curlList
#print axioms XuGap.SelectedSector.rayList.exact
#print axioms XuGap.SelectedSector.alternatingList.exact
#print axioms XuGap.SelectedSector.gradientList.exact
#print axioms XuGap.SelectedSector.currentList.exact
#print axioms XuGap.SelectedSector.curlList.exact
#print axioms XuGap.SelectedSector.differenceList
#print axioms XuGap.SelectedSector.represents.difference
end XuGap.SelectedSector
