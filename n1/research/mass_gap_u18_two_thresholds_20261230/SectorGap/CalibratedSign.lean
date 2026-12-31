import SectorGap.FluxWords
import SectorGap.FluxAverage

/-!
# A single signed reading at one cutoff

Only the signed combination of the nine errors is tested. Reflection
is read at that very cutoff, with an absolute tolerance per spin.
The constant term of the cylinder is q, the negative of the stress
contact in the limiting test. No energy reading or lower bound for
the Ward coefficient enters.
-/

noncomputable section
open LatticeGap
namespace SectorGap.Calibrated
open FluxTest

def smeared {n C q : ℝ} (Z : Flow n C q) (I : Mean) : Table :=
  fun u v => I.avg (Z.sample u v)

def PanelAt {tr : Trajectory} (X : Box tr) (i N : ℕ) (q ε : ℝ) : Prop :=
  ∃ (P : Panel X i) (n C : ℝ) (Z : Flow n C q) (I : Mean),
    C/n ≤ ε ∧
    (∀ α, -(ε/2) ≤ (P.form N α).re) ∧
    |read (P.matrix N) - read (smeared Z I)| ≤ ε

theorem PanelAt.upper {tr : Trajectory} {X : Box tr} {i N : ℕ} {q ε : ℝ}
    (h : PanelAt X i N q ε) : -q ≤ 84772 * ε := by
  obtain ⟨P,n,C,Z,I,price,rp,fit⟩ := h
  have low : -ε ≤ read (P.matrix N) := by
    rw [P.read_matrix,Fin.sum_univ_two]
    linarith [rp 0,rp 1]
  have bal := Z.balance I (M := smeared Z I) (d := 0) (by intro u v; simp [smeared])
  have rec := (abs_le.mp bal.recover).2
  linarith only [price,low,(abs_le.mp fit).2,rec]

def Reflected (tr : Trajectory) (i : ℕ) (c : ℕ → ℕ) (m ε : ℝ) : Prop :=
  ∃ (j : ℕ) (X : Box tr), PanelAt X i (c j) (-m) ε

theorem Reflected.upper {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {m ε : ℝ}
    (h : Reflected tr i c m ε) : m ≤ 84772 * ε := by
  obtain ⟨j,X,t⟩ := h
  simpa only [neg_neg] using t.upper

end SectorGap.Calibrated

#print axioms SectorGap.Calibrated.PanelAt.upper
#print axioms SectorGap.Calibrated.Reflected.upper
