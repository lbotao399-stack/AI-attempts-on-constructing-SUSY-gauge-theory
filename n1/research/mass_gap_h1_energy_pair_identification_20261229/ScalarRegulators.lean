import EnergyPair.Convergence
import EnergyPair.WordGram

/-!
Use the same finite-regulator word Gram for both subtracted
origins and for every integer-time sample of the norm. At each
fixed experiment the entries converge individually. One cofinal
test per positive slack suffices in either direction.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate Polynomial
namespace XuGap.EnergyPair

set_option maxHeartbeats 1000000

variable {W I : Type*} {L : Filter I}

theorem change_price {A B D : ℕ → ℝ} {v : ℝ}
    (bp : Tendsto B atTop (𝓝 v)) (dp : Tendsto D atTop (𝓝 v))
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, A n ≤ B n + ε) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, A n ≤ D n + ε := by
  intro ε he
  have cut := (bp.sub dp).eventually (gt_mem_nhds (show v-v < ε/2 by linarith))
  refine ((h (ε/2) (by positivity)).and_eventually cut).mono fun n hn => ?_
  have small : B n - D n < ε/2 := hn.2
  linarith [hn.1]

theorem replace_gram {M G Q : ℕ → W → W → ℂ} {b : ℝ}
    {v : (W →₀ ℂ) → ℝ}
    (g : ∀ a, Tendsto (fun n => (testMatrix (G n) a a).re) atTop (𝓝 (v a)))
    (q : ∀ a, Tendsto (fun n => (testMatrix (Q n) a a).re) atTop (𝓝 (v a)))
    (h : measuredBounds M G b) : measuredBounds M Q b :=
  ⟨h.1,fun a c => change_price (((g a).const_mul (b^2)).mul (g c))
    (((q a).const_mul (b^2)).mul (q c)) (h.2 a c)⟩

def regulatorBounds (L : Filter I) (N Q : ℕ → I → W → W → ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ a c : W →₀ ℂ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ᶠ i in L,
      ‖testMatrix (N n i) a c‖^2 ≤
        b^2 * (testMatrix (Q n i) a a).re * (testMatrix (Q n i) c c).re + ε

theorem regulator_iff [L.NeBot] {M G : ℕ → W → W → ℂ}
    {N Q : ℕ → I → W → W → ℂ}
    (hm : ∀ n x y, Tendsto (fun i => N n i x y) L (𝓝 (M n x y)))
    (hg : ∀ n x y, Tendsto (fun i => Q n i x y) L (𝓝 (G n x y))) (b : ℝ) :
    regulatorBounds L N Q b ↔ measuredBounds M G b := by
  constructor
  · intro h
    exact regulator_test hm hg h.1 h.2
  intro h
  refine ⟨h.1, fun a c ε he => ?_⟩
  refine (h.2 a c (ε/2) (by positivity)).mono fun n hn => ?_
  have val := (finite_matrix_limit (hm n) a c).norm.pow 2
  have left := (Complex.continuous_re.tendsto _).comp (finite_matrix_limit (hg n) a a)
  have right := (Complex.continuous_re.tendsto _).comp (finite_matrix_limit (hg n) c c)
  have bound := val.sub ((left.const_mul (b^2)).mul right)
  have late := bound.eventually (gt_mem_nhds (show
    ‖testMatrix (M n) a c‖^2 -
      b^2 * (testMatrix (G n) a a).re * (testMatrix (G n) c c).re < ε by linarith))
  exact (late.mono fun i hi => sub_le_iff_le_add'.mp (le_of_lt hi)).frequently

variable {ι : Type} {U : ℕ → I → Mat ι} {D : Mat ι}

theorem time_entry_limit
    (h : ∀ n u v, Tendsto (fun i => U n i u v) L (𝓝 (D u v)))
    (P : ℕ → ℝ[X]) (n : ℕ) (u v : Word ι) :
    Tendsto (fun i => wordTimes (U n i) P n u v) L (𝓝 (wordTimes D P n u v)) := by
  unfold wordTimes Polynomial.sum
  exact tendsto_finset_sum _ fun k _ => (h n u (List.replicate k none ++ v)).const_mul _

theorem subtraction_limit {N : ℕ → I → Mat ι} {M : ℕ → Mat ι}
    (hd : ∀ n u v, Tendsto (fun i => U n i u v) L (𝓝 (D u v)))
    (hm : ∀ n u v, Tendsto (fun i => N n i u v) L (𝓝 (M n u v))) (r s : ι)
    (n : ℕ) (u v : Word ι) :
    Tendsto (fun i => discrepancy (U n i) (N n i) r s u v) L
      (𝓝 (discrepancy D (M n) r s u v)) :=
  (hm n u v).sub ((hd n u (atOrigin r v)).add (hd n u (atOrigin s v)))

#print axioms XuGap.EnergyPair.change_price
#print axioms XuGap.EnergyPair.replace_gram
#print axioms XuGap.EnergyPair.regulatorBounds
#print axioms XuGap.EnergyPair.regulator_iff
#print axioms XuGap.EnergyPair.time_entry_limit
#print axioms XuGap.EnergyPair.subtraction_limit

end XuGap.EnergyPair
