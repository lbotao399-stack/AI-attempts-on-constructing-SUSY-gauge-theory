import LatticeDag.Split.Fields.Glue3
import LatticeDag.Split.Fields.Far
import SchwartzKernel.Atom

/-!
# Nodes for `OrderedKernel`

At ordered times a word of the limit has a smooth kernel. The proof uses no functions at points and no bound of a field between states.
* A shift in time of the later part of a word is a symmetric contraction for the positive form `gram` (`Contraction`). So all derivatives of a word in this shift
  are bounded by one fixed seminorm of the test functions (`TimeCut`).
* By rotation the same holds for each direction close to the time axis (`TurnCut`). Four such directions span the space.
* A bounded multilinear functional with these bounds decays on plane waves faster than any power (`CutDecay`), and its Fourier transform is the kernel
  (`KernelOfDecay`). The local kernels are glued (`GlueLater`).
-/

noncomputable section
open scoped ContDiff SchwartzMap Topology ComplexConjugate
open MeasureTheory Filter Function Metric GoT LatticeGap LatticeDag LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

/-- The supports lie in the balls of radius `r` around the points `y`. -/
def In {k : ℕ} (y : Fin k → E4) (r : ℝ) (f : Fin k → Test) : Prop := ∀ j, tsupport (f j) ⊆ closedBall (y j) r

/-- The tests from the place `j` on are moved by `v`. -/
def cut {k : ℕ} (j : Fin k) (v : E4) (f : Fin k → Test) : Fin k → Test := fun i => if j ≤ i then shiftT v (f i) else f i

/-- A functional of `k` test functions, linear in each one. -/
abbrev Multil (k : ℕ) := MultilinearMap ℂ (fun _ : Fin k => Test) ℂ

/-- Bounded by a product of one seminorm. -/
def BddBy {k : ℕ} (W : Multil k) (m : ℕ) : Prop := ∃ C : ℝ, ∀ f, ‖W f‖ ≤ C * ∏ j, sn m (f j)

/-- All derivatives in the shift by `t • n` from the place `j` on, at `t = 0`, are bounded by the seminorm `m`. Only the constant depends on the order `l`. -/
def CutBdd {k : ℕ} (y : Fin k → E4) (r : ℝ) (m : ℕ) (T : (Fin k → Test) → ℂ) (j : Fin k) (n : E4) : Prop :=
  ∀ l : ℕ, ∃ C : ℝ, ∀ f, In y r f → ‖iteratedDeriv l (fun t : ℝ => T (cut j (t • n) f)) 0‖ ≤ C * ∏ i, sn m (f i)

/-! ## Analysis -/

/-- **Node.** The derivative of a bounded functional along a shift. -/
def CutDeriv : Prop :=
  ∀ (k : ℕ) (W : Multil k) (m : ℕ), BddBy W m → ∀ (j : Fin k) (n : E4) (f : Fin k → Test) (t : ℝ),
    HasDerivAt (fun t : ℝ => W (cut j (t • n) f))
      (-∑ i ∈ Finset.univ.filter (j ≤ ·), W (cut j (t • n) (update f i (SchwartzMap.pderivCLM ℂ n (f i))))) t

/-- **Node.** Bounds on the pure derivatives in four directions give decay on plane waves, faster than any power. -/
def CutDecay : Prop :=
  ∀ (k : ℕ) (W : Multil k) (m : ℕ), BddBy W m → ∀ (y : Fin k → E4) (r : ℝ) (n : Fin 4 → E4), LinearIndependent ℝ n →
    (∀ j a, CutBdd y r m W j (n a)) → ∀ χ : Fin k → Test, (∀ j, HasCompactSupport (χ j)) → In y r χ →
      ∀ N : ℕ, ∃ C : ℝ, ∀ p : Fin k → E4, (1 + ‖p‖) ^ N * ‖W fun j => atom (χ j) (0, p j)‖ ≤ C

/-- **Node.** A functional that decays on plane waves has a smooth kernel where the cutoff is 1. -/
def KernelOfDecay : Prop :=
  ∀ (k : ℕ) (W : Multil k) (m : ℕ), BddBy W m → ∀ (y : Fin k → E4) (r : ℝ) (χ : Fin k → Test), (∀ j, HasCompactSupport (χ j)) →
    (∀ j, ∀ x ∈ closedBall (y j) r, χ j x = 1) →
      (∀ N : ℕ, ∃ C : ℝ, ∀ p : Fin k → E4, (1 + ‖p‖) ^ N * ‖W fun j => atom (χ j) (0, p j)‖ ≤ C) →
        ∃ g : (Fin k → E4) → ℂ, ContDiff ℝ ∞ g ∧ ∀ f, In y r f → W f = ∫ x : Fin k → E4, g x * ∏ j, f j (x j)

/-- **Node.** Near a point a functional is the restriction of a functional that is defined and bounded for all tests. Multiply each test by a cutoff. -/
def Extend : Prop :=
  ∀ (k : ℕ) (T : (Fin k → Test) → ℂ) (y : Fin k → E4) (r C : ℝ) (m : ℕ), 0 < r → (∀ f, In y r f → ‖T f‖ ≤ C * ∏ j, sn m (f j)) →
    (∀ f (a : Fin k) x x', In y r (update f a x) → In y r (update f a x') → T (update f a (x + x')) = T (update f a x) + T (update f a x')) →
    (∀ f (a : Fin k) (c : ℂ) x, In y r (update f a x) → T (update f a (c • x)) = c * T (update f a x)) →
      ∃ (W : Multil k) (m' : ℕ), BddBy W m' ∧ ∀ f, In y (r / 2) f → W f = T f

/-- **Node.** Four independent directions close to the time axis. -/
def Directions : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : Fin 4 → E4, LinearIndependent ℝ n ∧ ∀ a, ‖n a‖ = 1 ∧ ‖n a - e0‖ < ε

/-- **Node.** A positive kernel on a set with a symmetric shift. If the kernel stays bounded under the shift, the shift is a contraction, and the derivatives at a
positive time are bounded by the norms, with constants that depend only on the order and the time. -/
def Contraction : Prop :=
  ∀ (l : ℕ) (t : ℝ), 0 < t → ∃ C : ℝ, ∀ (I : Type) (K : I → I → ℂ) (τ : ℝ → I → I),
    (∀ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → I), 0 ≤ (∑ a, ∑ b, star (c a) * c b * K (F a) (F b)).re ∧ (∑ a, ∑ b, star (c a) * c b * K (F a) (F b)).im = 0) →
    (∀ a, τ 0 a = a) → (∀ s t, 0 ≤ s → 0 ≤ t → ∀ a, τ s (τ t a) = τ (s + t) a) → (∀ t, 0 ≤ t → ∀ a b, K (τ t a) b = K a (τ t b)) →
    (∀ a b, ∃ C : ℝ, ∀ t, 0 ≤ t → ‖K a (τ t b)‖ ≤ C) → (∀ a b, ContDiffOn ℝ ∞ (fun t => K a (τ t b)) (Set.Ioi 0)) →
      ∀ a b, ‖iteratedDeriv l (fun t => K a (τ t b)) t‖ ≤ C * (√(K a a).re * √(K b b).re)

/-! ## Words with ordered times -/

section Words
variable {tr : Trajectory} (R : Renormalization tr)

/-- On ordered tests a functional is linear in each label and in each test. -/
structure OrderedMulti {k : ℕ} (T : (Fin k → Label) → (Fin k → Test) → ℂ) : Prop where
  addL : ∀ V f (a : Fin k) x x', TimeOrdered f → T (update V a (x + x')) f = T (update V a x) f + T (update V a x') f
  smulL : ∀ V f (a : Fin k) (c : ℂ) x, TimeOrdered f → T (update V a (c • x)) f = c * T (update V a x) f
  addR : ∀ V f (a : Fin k) x x', TimeOrdered (update f a x) → TimeOrdered (update f a x') →
    T V (update f a (x + x')) = T V (update f a x) + T V (update f a x')
  smulR : ∀ V f (a : Fin k) (c : ℂ) x, TimeOrdered (update f a x) → T V (update f a (c • x)) = c * T V (update f a x)

/-- **Node.** The limit is linear on ordered tests. -/
def LimitMulti : Prop := ∀ (s : Selection R) (k : ℕ), OrderedMulti (s.S k)

/-- **Node.** Near a point with ordered times the limit is bounded by a product of seminorms. -/
def LimitBdd : Prop :=
  ∀ (s : Selection R) (k : ℕ) (V : Fin k → Label), ∀ y ∈ Later (k := k), ∃ r > 0, ∃ (m : ℕ) (C : ℝ), ∀ f, In y r f → ‖s.S k V f‖ ≤ C * ∏ j, sn m (f j)

/-- **Node.** A word stays bounded when its later part is moved to later times. This is `Split.far` without functions at points. -/
def FarBdd : Prop :=
  ∀ (s : Selection R) (u v : Wd), Ordered (u ++ v) → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖val s.S (u ++ mv (t • e0) v)‖ ≤ C

/-- **Node.** The derivatives in a shift in time. The radius and the seminorm do not depend on the order. -/
def TimeCut : Prop :=
  ∀ (s : Selection R) (k : ℕ) (V : Fin k → Label), ∀ y ∈ Later (k := k), ∀ j, ∃ r > 0, ∃ m, CutBdd y r m (s.S k V) j e0

/-- **Node.** The same for each direction close to the time axis. -/
def TurnCut : Prop :=
  ∀ (s : Selection R) (k : ℕ), ∀ y ∈ Later (k := k), ∃ ε > 0, ∀ n : E4, ‖n‖ = 1 → ‖n - e0‖ < ε → ∀ (V : Fin k → Label) (j : Fin k),
    ∃ r > 0, ∃ m, CutBdd y r m (s.S k V) j n

end Words

/-- **Node.** Local smooth kernels at ordered times give one smooth kernel. -/
def GlueLater : Prop :=
  ∀ (k : ℕ) (T : (Fin k → Label) → (Fin k → Test) → ℂ), OrderedMulti T →
    (∀ V, ∀ y ∈ Later (k := k), ∃ r > 0, ∃ g : (Fin k → E4) → ℂ, ContDiff ℝ ∞ g ∧ ∀ f, In y r f → T V f = ∫ x : Fin k → E4, g x * ∏ j, f j (x j)) →
      ∃ K : Kern k, (∀ V, ContDiffOn ℝ ∞ (fun x => K x V) Later) ∧ ∀ V f, TimeOrdered f → T V f = ∫ x : Fin k → E4, K x V * ∏ j, f j (x j)

end Recon.Smooth
