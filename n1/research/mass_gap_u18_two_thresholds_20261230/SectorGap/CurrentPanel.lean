import SectorGap.PlainReadings
import SectorGap.CalibratedSign

/-!
# Three ordinary current pairs in each row of the signed test

Use the three smears directly. Expanding the time current in an
additional list of labels is unnecessary. The reflected label is
the actual lattice reflection of the time current.
-/

noncomputable section
open MeasureTheory Filter GoT LatticeGap LatticeDag BoundsSplit NameList Symmetry
open LatticeSymm
namespace SectorGap.FiniteCell
open FluxTest
variable {tr : Trajectory} {X : Box tr} {i : ℕ} {s t : ℂ}

structure Three (X : Box tr) (i : ℕ) where
  f : Fin 3 → GoT.Test
  d : ℝ
  pos : 0 < d
  allowed : ∀ α, X.U 0 α ∈ X.D.G
  inside : ∀ j, ∀ x ∈ tsupport (f j), ∀ μ, |x μ| ≤ tr.side i / 2 - d
  forward : ∀ j, ∀ x ∈ tsupport (f j), d ≤ x 0

namespace Three

def panel (T : Three X i) : Panel X i where
  m := 3
  f := T.f
  V α _ := X.U 0 α
  test _ j := T.f j
  z _ j u := if u = j then 1 else 0
  tied := by intro α j; simp [ite_smul]
  same := by
    intro α j u h
    by_cases e : u = j
    · rw [e]
    simp [e] at h
  d := T.d
  pos := T.pos
  allowed α _ := T.allowed α
  inside _ j := T.inside j
  forward _ j := T.forward j

def signal (T : Three X i) (N : ℕ) (α : Fin 2) :=
  ∑ j, ∑ k, (w j : ℂ) * (w k : ℂ) * LatticeGap.Xi.corrA X.D.R i N
    [(ρ (X.U 0 α),reflT 0 (T.f j)),(X.U 0 α,T.f k)]

theorem signed (T : Three X i) (α : Fin 2) (j : Fin 3) :
    T.panel.signed α j = (w j : ℂ) := by
  simp [Panel.signed,panel]

theorem pair (T : Three X i) (h : X.U = current s t)
    (z : X.D.z = Ordered.meanO X.D.R) (θ : ∀ V, X.D.θ 0 V = ρ V)
    (N : ℕ) (α : Fin 2) (j k : Fin 3) :
    T.panel.pair N α j k = LatticeGap.Xi.corrA X.D.R i N
      [(ρ (X.U 0 α),reflT 0 (T.f j)),(X.U 0 α,T.f k)] := by
  change Ordered.wordO X.D.R X.D.z i N
    [(X.D.θ 0 (X.U 0 α),reflT 0 (T.f j)),(X.U 0 α,T.f k)] = _
  rw [θ]
  apply read_plain i N z
  have d : X.U 0 α ∈ Label.dim 8 := by
    rw [h]
    exact labelDim_mono (by decide : 7 ≤ 8) (current_dim _ _ _ _)
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  rintro _ (rfl|rfl)
  · exact lrefl_dim _ d
  exact d

theorem form (T : Three X i) (h : X.U = current s t)
    (z : X.D.z = Ordered.meanO X.D.R) (θ : ∀ V, X.D.θ 0 V = ρ V)
    (N : ℕ) (α : Fin 2) : T.panel.form N α = T.signal N α := by
  unfold Panel.form signal
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [signed,signed,pair T h z θ,Complex.star_def,Complex.conj_ofReal]

end Three

def Signed (X : Box tr) (i N : ℕ) (q ε : ℝ) : Prop :=
  ∃ (T : Three X i) (n C : ℝ) (Z : Flow n C q) (I : Mean),
    C/n ≤ ε ∧ (∀ α, -(ε/2) ≤ (T.signal N α).re) ∧
      |(∑ α, (T.signal N α).re) - read (Calibrated.smeared Z I)| ≤ ε

theorem Signed.panel {N : ℕ} {q ε : ℝ} (u : Signed X i N q ε)
    (h : X.U = current s t) (z : X.D.z = Ordered.meanO X.D.R)
    (θ : ∀ V, X.D.θ 0 V = ρ V) :
    Calibrated.PanelAt X i N q ε := by
  obtain ⟨T,n,C,Z,I,a,b,c⟩ := u
  refine ⟨T.panel,n,C,Z,I,a,fun α => ?_,?_⟩
  · rw [T.form h z θ]
    exact b α
  rw [T.panel.read_matrix]
  simpa only [T.form h z θ] using c

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.Three.signed
#print axioms SectorGap.FiniteCell.Three.pair
#print axioms SectorGap.FiniteCell.Three.form
#print axioms SectorGap.FiniteCell.Signed.panel
