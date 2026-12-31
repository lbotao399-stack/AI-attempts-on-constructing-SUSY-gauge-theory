import SparseRunning.OnePair

/-! An optional sufficient finite-lattice test before any selection. It uses the original names, subtraction and trajectory, with no scalar limit argument in the hypothesis. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open LatticeDag.NameList
namespace SparseRunning

variable {tr : Trajectory}

def rawSize (R : Renormalization tr) (z : Shift) (n : Names) (f g : Test) (h : ℝ) (m i N : ℕ) :=
  ‖detPair R z n.φ n.φb (dilate (radius h m) f) (dilate (radius h m) g) i N‖

def BeforeSelection (R : Renormalization tr) (n : Names) : Prop :=
  ∃ f g : Test, TimeOrdered ![f,g] ∧ ∃ h : ℝ, 0 < h ∧ ∃ z : Shift,
    (∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m ≥ M, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ j : Fin 21,
      rawSize R z n f g h (m+j.val) i N < ε * scale tr h (m+j.val) i N) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ C : ℝ, 0 < C → ∃ m : ℕ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      C * ρ ^ m * scale tr h m i N < rawSize R z n f g h m i N)

theorem pass_down {R : Renormalization tr} (s : Selection R) {p : ℕ → ℕ → Prop}
    (a : ∀ᶠ i in atTop, ∀ᶠ N in atTop, p i N) :
    ∃ᶠ i in atTop, ∃ᶠ N in atTop, p (s.p i) (s.c N) :=
  ((s.hp.tendsto_atTop.eventually a).mono fun _ v => (s.hc.tendsto_atTop.eventually v).frequently).frequently

theorem native_of_before {P : Programme} {n : Names} (t : BeforeSelection P.R n) :
    NativePair P n := by
  obtain ⟨f,g,o,h,hp,z,u,v⟩ := t
  intro s _
  refine ⟨f,g,o,h,hp,fixed_grid (P := P) (n := n) s z o h ?_ ?_⟩
  · intro ε e M
    obtain ⟨m,hm,a⟩ := u ε e M
    exact ⟨m,hm,pass_down s a⟩
  · intro ρ p q C r
    obtain ⟨m,a⟩ := v ρ p q C r
    exact ⟨m,pass_down s a⟩

end SparseRunning

#print axioms SparseRunning.pass_down
#print axioms SparseRunning.native_of_before
