import ActualCurrentWardRead432
import ChargeCalibration.Cell

/-! The mass projection and seven Ward rows use literal limits of
one common physical AP experiment. The native adaptive lemma receives
that exact experiment after the original row and mass estimates. -/
noncomputable section
namespace ChargeCalibration
open LatticeGap GoT Filter Topology
open scoped BigOperators

/-- Original fixed mass experiment: two current insertions, with
fixed contraction rule (applied to the actual unit current) and a fixed test evaluated on the
literal microscopic field word. No per-experiment choice of z or
rescaling of the mass coefficient. -/
structure ActualMassTemplate (C : ℝ) where
  n : ℕ
  coeff : Direction → Fin n → ℂ
  word : Fin n → CalibrationWord
  profiles : CalibrationProfile → Test
  price : Fin n → ℝ
  total : ∀ u, ∑ k, ‖coeff u k‖ * price k ≤ C
  two_current : ∀ k, ∃ (l r : CurrentKind) (ν μ α β : Fin 4)
    (p s : CalibrationProfile), word k = [⟨.current l ν α,p⟩,⟨.current r μ β,s⟩]
  separated : ∀ k, (word k).Pairwise fun p s =>
    Disjoint (tsupport (profiles p.profile)) (tsupport (profiles s.profile))

structure ActualMassRead (tr : Trajectory) (i : ℕ) (c : ℕ → ℕ)
    (columns : ℕ → ActualMinColumns) (t h : ℕ → ℝ)
    (z : ℂ) (C W m : ℝ) (T : ActualMassTemplate C) (u : Direction) where
  observed : Fin T.n → ℂ
  limits : ∀ k, Tendsto (fun j =>
    qRefWordRead tr i (c j) 0 (columns (c j)) (t (c j)) (h (c j)) T.profiles (T.word k))
    atTop (𝓝 (observed k))
  contact : Tendsto (fun j => readSum (T.coeff u) (fun k =>
    qRefWordRead tr i (c j) 0 (columns (c j)) (t (c j)) (h (c j)) T.profiles (T.word k)))
    atTop (𝓝 ((m:ℂ)*z))
  cost : ∀ k, ‖observed k‖ ≤ T.price k * W

/-- No replacement or free limit of the physical contact row. -/
theorem mass_of_actual_read {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ}
    {z : ℂ} {C W m : ℝ} {T : ActualMassTemplate C} {u : Direction}
    (M : ActualMassRead tr i c columns t h z C W m T u) :
    MassTest z C W m := by
  have hlim : Tendsto (fun j => readSum (T.coeff u) (fun k =>
      qRefWordRead tr i (c j) 0 (columns (c j)) (t (c j)) (h (c j)) T.profiles (T.word k)))
    atTop (𝓝 (readSum (T.coeff u) M.observed)) := by
    unfold readSum
    exact tendsto_finset_sum _ (fun k _ => tendsto_const_nhds.mul (M.limits k))
  exact ⟨T.n,T.coeff u,M.observed,T.price,tendsto_nhds_unique M.contact hlim,M.cost,T.total u⟩

/-- Assemble one literal experiment. The physical column chain,
fixed denominator, fixed mesh profiles, and all contact rows appear
on one history. The remaining supplied estimates are the actual
original cutoff/partition/Wick and contact limit statements. -/
structure ActualExperiment (d : Cell) (W a m : ℝ)
    (tr : Trajectory) (i : ℕ) (c : ℕ → ℕ) (columns : ℕ → ActualMinColumns)
    (t h : ℕ → ℝ) (base : ActualCalibrationProfiles) (M : ActualMassTemplate d.C) where
  chain : Chain d.k
  profiles : ℕ → CalibrationProfile → Test
  qread : ∀ q > d.s, ActualQRead tr i q c columns t h base (profiles q)
  physical : ActualCurrentBinding tr c columns d.k chain
  panel : ∀ q > d.s,
    ActualRawPanel (chain.frame q) d.b d.k.L q W d.C₀ (d.ε q)
  same_panel : ∀ q (hq : d.s < q), (panel q hq).observed = (qread q hq).observed
  ward : ∀ q > d.s, ActualColumnWardResiduals (chain.frame q).r a
    (fun j => physical.physical.coeff j q)
    (finiteReadings tr i q c columns t h (profiles q))
  mass : ActualMassRead tr i c columns t h d.z d.C W m M (chain.dir 0)

/-- The packaged original cell experiment now has the exact observed
seven rows and mass projection from the common q-reference source. -/
def experiment_of_actual_read {d : Cell} {W a m : ℝ}
    {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ}
    {base : ActualCalibrationProfiles} {M : ActualMassTemplate d.C}
    (A : ActualExperiment d W a m tr i c columns t h base M) :
    Experiment d W a m where
  chain := A.chain
  raw := fun q => if hq : d.s < q then rawReadings (A.qread q hq).observed
    else ⟨0,0,0,0,0,0,0⟩
  mass := mass_of_actual_read A.mass
  ward := by
    intro q hq
    simp only [dif_pos hq]
    exact ward_of_actual_columns (A.qread q hq) A.physical a (A.ward q hq)
  words := by
    intro q hq
    simp only [dif_pos hq]
    exact actual_q_panel_read (A.qread q hq) (A.panel q hq) (A.same_panel q hq)

end ChargeCalibration

#print axioms ChargeCalibration.mass_of_actual_read
#print axioms ChargeCalibration.experiment_of_actual_read

namespace ChargeCalibration
open LatticeGap GoT
open scoped BigOperators ComplexConjugate

abbrev MassIndex := Fin 4 × Fin 2 × Fin 2

def kindIndex (i : Fin 2) : CurrentKind := if i=0 then .S else .T

def coefficientIndex (u : Direction) (i : Fin 2) : ℂ := if i=0 then u.σ else u.τ

theorem coefficientIndex_norm_le_one (u : Direction) (i : Fin 2) :
    ‖coefficientIndex u i‖ ≤ 1 := by
  have h := u.unit
  fin_cases i <;> simp [coefficientIndex] <;>
    nlinarith [norm_nonneg u.σ,norm_nonneg u.τ]

/-- The 16 actual terms of original Vacuum(19): μ=3 (Euclidean time),
α=0, opposite full spin index 3. First insertion is the reflected
current, second the original current. q=0 current unit. Derivative
profile here is ORDINARY ∂_ν f, without the calibration a_q stripping. -/
def massWord (t : MassIndex) : CalibrationWord :=
  [⟨.current (kindIndex t.2.1) t.1 3, .df t.1⟩,
   ⟨.current (kindIndex t.2.2) 3 0, .g⟩]

def massCoeff (u : Direction) (t : MassIndex) : ℂ :=
  conj (coefficientIndex u t.2.1) * coefficientIndex u t.2.2

theorem massCoeff_norm_le_one (u : Direction) (t : MassIndex) :
    ‖massCoeff u t‖ ≤ 1 := by
  rw [massCoeff,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (coefficientIndex_norm_le_one u _) (norm_nonneg _)
    (coefficientIndex_norm_le_one u _)

/-- Choose one fixed cell pair of profiles f,g with separated supports of
∂f and g, with g having integral1. All price bounds can be enlarged to
the same P chosen once from the finite 16 word estimates. -/
def fixedMassTemplate (P : ℝ) (hP : 0 ≤ P)
    (profiles : CalibrationProfile → Test)
    (hsep : ∀ ν, Disjoint (tsupport (profiles (.df ν))) (tsupport (profiles .g))) :
    ActualMassTemplate (16*P) where
  n := Fintype.card MassIndex
  word := massWord ∘ (Fintype.equivFin MassIndex).symm
  coeff u := massCoeff u ∘ (Fintype.equivFin MassIndex).symm
  profiles := profiles
  price := fun _ => P
  total u := by
    calc
      _ ≤ ∑ _ : Fin (Fintype.card MassIndex), P := by
        apply Finset.sum_le_sum
        intro j _
        exact (mul_le_mul_of_nonneg_right
          (massCoeff_norm_le_one u ((Fintype.equivFin MassIndex).symm j)) hP).trans_eq
          (one_mul P)
      _ = _ := by norm_num [MassIndex]
  two_current j := by
    let t := (Fintype.equivFin MassIndex).symm j
    exact ⟨kindIndex t.2.1,kindIndex t.2.2,t.1,3,3,0,.df t.1,.g,rfl⟩
  separated j := by
    let t := (Fintype.equivFin MassIndex).symm j
    simpa [massWord,t] using hsep t.1

end ChargeCalibration

#print axioms ChargeCalibration.massCoeff_norm_le_one
#print axioms ChargeCalibration.fixedMassTemplate

namespace ChargeCalibration
open LatticeGap GoT MeasureTheory

/-- Original nonzero contact detector for the time component. The
dotted output index1 corresponds to full old spin index3. -/
noncomputable def massContactZ (g : Test) : ℂ :=
  literalT 0 0 1 * ∫ x : E4, g x

theorem massContactZ_eq {g : Test} (hg : (∫ x : E4, g x) = 1) :
    massContactZ g = -1 := by
  rw [massContactZ,time_entry,hg,mul_one]

theorem massContactZ_ne {g : Test} (hg : (∫ x : E4, g x) = 1) :
    massContactZ g ≠ 0 := by
  rw [massContactZ_eq hg]
  norm_num

end ChargeCalibration

#print axioms ChargeCalibration.massContactZ_ne
