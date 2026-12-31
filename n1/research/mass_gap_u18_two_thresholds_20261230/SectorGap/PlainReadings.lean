import SectorGap.CurrentContacts

/-! # Seven exact tests without self-contractions -/

noncomputable section
open GoT LatticeGap LatticeDag BoundsSplit ChargeCalibration
namespace SectorGap.FiniteCell

variable {tr : Trajectory} {X : FluxTest.Box tr} {p : Frame} {w : Direction}
    {t : Tests} (i N : ℕ) (C : Currents X p w)
    (z : X.D.z = Ordered.meanO X.D.R) (a : C.unbarred = basis) (b : C.barred = barred)

include z in
theorem read_plain (y : Word) (hy : ∀ p ∈ y, p.1 ∈ Label.dim 8) :
    Ordered.wordO X.D.R X.D.z i N y = LatticeGap.Xi.corrA X.D.R i N y := by
  rw [z,← Ordered.corrAO_eq,LocalOrder.agreement X.D.R i N y hy]

include z a in
theorem read_div (h : Low t) (u : Fin t.m) (j : Fin 2) :
    C.divWord i N (t.conservation u) j = plainDiv X i N (t.conservation u) j := by
  unfold Currents.divWord plainDiv
  rw [a]
  apply congrArg ((t.conservation u).coeff * ·)
  refine Finset.sum_congr rfl fun ν _ => read_plain i N z _ ?_
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  rintro _ (rfl|rfl)
  · exact labelDim_mono (by decide : 7 ≤ 8) (basis_dim _ _ _)
  exact h.outside u

include z in
theorem read_right (h : Low t) (u : Fin t.n) :
    Currents.rightWord X i N (t.derivative u) = plainRight X i N (t.derivative u) := by
  unfold Currents.rightWord plainRight
  apply congrArg ((t.derivative u).coeff * ·)
  apply read_plain i N z
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  rintro _ (rfl|rfl)
  · exact h.left u
  exact h.right u

include z a b in
theorem read_nested (h : Low t) (u : Fin t.k) (j k : Fin 2) :
    C.nestedWord i N (t.contact u) j k = plainNested X i N (t.contact u) j k := by
  unfold Currents.nestedWord plainNested
  rw [a,b]
  apply congrArg ((t.contact u).coeff * ·)
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    read_plain i N z _ ?_
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  rintro _ (rfl|rfl|rfl|rfl)
  · exact h.l u
  · exact labelDim_mono (by decide : 7 ≤ 8) (bar_dim _ _ _)
  · exact labelDim_mono (by decide : 7 ≤ 8) (basis_dim _ _ _)
  exact h.r u

include z a b in
theorem all_readings (h : Low t) : C.rows i N t = ordinary X i N p t := by
  unfold Currents.rows Currents.pair ordinary
  simp only [read_div i N C z a h,read_right i N z h,read_nested i N C z a b h]

include z a b in
theorem reading_contraction (h : Low t) :
    ∑ j, ∑ k, star (column p w j) * column p w k * C.pair i N t j k =
      (p.Λ : ℂ)^2 * flux w (ordinary X i N p t) := by
  rw [← all_readings i N C z a b h,C.contraction]

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.read_plain
#print axioms SectorGap.FiniteCell.read_div
#print axioms SectorGap.FiniteCell.read_right
#print axioms SectorGap.FiniteCell.read_nested
#print axioms SectorGap.FiniteCell.all_readings
#print axioms SectorGap.FiniteCell.reading_contraction
