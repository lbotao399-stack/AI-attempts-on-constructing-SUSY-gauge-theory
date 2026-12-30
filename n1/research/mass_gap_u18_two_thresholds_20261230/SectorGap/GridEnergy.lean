import LatticeOpen.Weaker
import SectorGap.GridIff
import LatticeDag.Split.Lattice

/-!
# The family hypotheses with only finite real tests for twist and energy

The two signs of the magnitude test give growth. A separate negative
part test at the single exponent 1 suffices for the sign at bounded
deficit, and follows from that sign together with growth at 1/2.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.EnergyGrid

variable {fam : CouplingFamily} {S : Disk fam}

/-- No external uniform lower bound on H is required. -/
theorem minimum (size : PartitionSize S) :
    ∃ M : ℝ, ∀ i, ∀ x ∈ Ioo fam.lo fam.hi, ∀ c H r e, LimitsAt S x i c H r e → -M ≤ H := by
  obtain ⟨M,b⟩ := size
  refine ⟨M,fun i x hx c H r e t => ?_⟩
  have h := Ioo_subset_Icc_self hx
  have lo : Real.exp (-(v S i * H)) ≤ Real.exp (M * v S i) := by
    refine le_of_tendsto' t.vacuum fun j => ?_
    rw [← a_eq S h]
    exact (Complex.re_le_norm _).trans (((b i (c j)).2.2 _ (inside S h)).1)
  have u := Real.exp_le_exp.mp lo
  exact (mul_le_mul_iff_of_pos_left (volume S i)).mp (by linarith)

theorem Tests.growth (size : PartitionSize S) (rate : CouplingRate S)
    (flux : FluxNonneg) (t : Tests S) : EnergyGrowth S := by
  intro η hη
  obtain ⟨C,_,w⟩ := t.magnitude η hη
  refine ⟨C,fun i x hx c hc H r e u => ?_⟩
  have above := (test_iff size rate flux hη).mp (w i).1 x hx c hc _ _ _ u
  have below := (test_iff size rate flux hη).mp (w i).2 x hx c hc _ _ _ u
  rw [abs_le]
  exact ⟨by linarith,by linarith⟩

theorem Tests.sign (size : PartitionSize S) (rate : CouplingRate S)
    (flux : FluxNonneg) (t : Tests S) : EnergyNonneg S := by
  intro K ε hε
  have hp := div_pos hε (Real.exp_pos K)
  filter_upwards [t.lower _ hp] with i h
  intro x hx c hc H r e u hH
  have b := (test_iff size rate flux one_pos).mp h x hx c hc _ _ _ u
  rw [neg_one_mul,one_mul] at b
  exact b.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hH) hp.le).trans_eq
    (div_mul_cancel₀ _ (Real.exp_pos K).ne'))

theorem tests_iff (size : PartitionSize S) (rate : CouplingRate S) (flux : FluxNonneg) :
    Tests S ↔ TwistBound S ∧ EnergyGrowth S ∧ EnergyNonneg S := by
  refine ⟨fun w => ⟨(twist_iff size rate).mp w.twist,
    w.growth size rate flux,w.sign size rate flux⟩,?_⟩
  rintro ⟨tw,growth,sign⟩
  have price (η : ℝ) (hη : 0 < η) : ∃ C > 0, ∀ i, ∀ x ∈ Ioo fam.lo fam.hi,
      ∀ c, StrictMono c → ∀ H r e, LimitsAt S x i c H r e → |e| ≤ C * Real.exp (η*H) := by
    obtain ⟨C,b⟩ := growth η hη
    exact ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),
      fun i x hx c hc H r e u => (b i x hx c hc H r e u).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩
  refine ⟨(twist_iff size rate).mpr tw,?_,?_⟩
  · intro η hη
    obtain ⟨C,hC,b⟩ := price η hη
    refine ⟨C,hC,fun i => ⟨(test_iff size rate flux hη).mpr ?_,
      (test_iff size rate flux hη).mpr ?_⟩⟩
    · intro x hx c hc H r e u
      rw [one_mul]
      exact (le_abs_self _).trans (b i x hx c hc H r e u)
    · intro x hx c hc H r e u
      rw [neg_one_mul]
      exact (neg_le_abs _).trans (b i x hx c hc H r e u)
  · intro ε hε
    obtain ⟨M,hm⟩ := minimum size
    obtain ⟨C,hC,b⟩ := price (1/2) (by norm_num)
    filter_upwards [sign (2 * Real.log (C/ε)) _ (mul_pos hε (Real.exp_pos (-M)))] with i h
    apply (test_iff size rate flux one_pos).mpr
    intro x hx c hc H r e u
    rw [neg_one_mul,one_mul]
    rcases le_total H (2 * Real.log (C/ε)) with l|l
    · exact low_deficit (hm i x hx c H r e u) hε (h x hx c hc H r e u l)
    · exact high_deficit hC hε l (b i x hx c hc H r e u)

/-- Every physical-family input is about finite lattices. -/
structure Local (S : Disk fam) (l K : ℕ) (C : ℝ) : Prop where
  bound : PartitionBound S
  point : OnePoint S
  small : LatticeOpen.SmallEach S (l*K)
  coupling : CouplingRate S
  shift : LatticeOpen.ShiftBounds fam l K C
  tests : Tests S

theorem family_iff {l K : ℕ} {C : ℝ} {W : ℕ → ℕ → ℂ → ℂ}
    (form : Formulas S W) (h₀ : 0 < C) (hol : PartitionHolomorphic) (flux : FluxNonneg) :
    Local S l K C ↔ FamilyEstimates S l K C := by
  constructor
  · intro h
    obtain ⟨tw,growth,sign⟩ :=
      (tests_iff (partitionSize form hol h.coupling h.bound) h.coupling flux).mp h.tests
    have cap := partitionSize form hol h.coupling h.bound
    exact ⟨h.bound,h.point,tw,(PhysicalSector.small_iff cap).mpr h.small,h.coupling,
      (PhysicalSector.shift_iff (LatticeOpen.bareOf S form) h.coupling h₀).mpr h.shift,growth,sign⟩
  · intro h
    have weak := LatticeOpen.weak_of_strong h form h₀
    exact ⟨h.bound,h.point,weak.small,h.coupling,weak.shift,
      (tests_iff (partitionSize form hol h.coupling h.bound) h.coupling flux).mpr
        ⟨h.twist,h.growth,h.sign⟩⟩

end SectorGap.EnergyGrid

#print axioms SectorGap.EnergyGrid.minimum
#print axioms SectorGap.EnergyGrid.Tests.growth
#print axioms SectorGap.EnergyGrid.Tests.sign
#print axioms SectorGap.EnergyGrid.tests_iff
#print axioms SectorGap.EnergyGrid.family_iff
