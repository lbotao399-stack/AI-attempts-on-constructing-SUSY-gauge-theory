import SectorGap.DipoleRows

/-!
# Reading the rows in the same mixture

All equations are transported through the original read map,
including the derivative of R on the stress row.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes
namespace SectorGap.Dipole

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {n : Names}

theorem named_axial (h : HasNames n M) (i) :
    M.read (axialLabel n i) = axial M.T i := by
  simp only [axialLabel,axial,Theory.bi,map_sum,map_smul,h.R]

theorem named_fixed (B : Built S G o M) (h : HasNames n M) :
    (∀ i, M.read (fixed o n i) = 0) ↔
      (∀ p, matchesAt M.T (planes p)) ∧
      (∀ p, M.T.rot (planes p) M.T.φ = M.T.φ) ∧
      (∀ p, axialAt M.T (planes p)) ∧
      (∀ α, M.T.δb α M.T.φ = 0) := by
  simp only [Fixed,Probe,Sum.forall,Prod.forall,fixed,Sum.elim_inl,Sum.elim_inr,
    defect,axialError,matchesAt,axialAt,map_sub,sub_eq_zero,map_sum,map_smul,← B.rot,
    named_current h,named_axial h,h.φ,h.δb]

theorem named_first (B : Built S G o M) (h : HasNames n M) (μ ν) :
    M.read (improve1 o n μ ν) = M.T.C1 μ ν := by
  simp only [improve1,C1,divR,map_sub,map_sum,apply_ite M.read,map_zero,← B.der,h.R]

theorem named_third (B : Built S G o M) (h : HasNames n M) (μ ν) :
    M.read (improve3 o n μ ν) = M.T.C3 μ ν := by
  simp only [improve3,C3,map_sum,map_smul,← B.der,h.R]

theorem named_stress (B : Built S G o M) (h : HasNames n M) (a : ℝ) :
    (∀ i, M.read (stressTarget n i) = (a : ℂ) • M.read (stressColumn o n i)) ↔
      ∀ α' μ α, M.T.δb α' (M.T.J μ α) = (a : ℂ) • ∑ ν, tm ν α α' •
        (M.T.Θ μ ν + (1 / 2 : ℂ) • M.T.C1 μ ν + (1 / 4 : ℂ) • M.T.C3 μ ν) := by
  simp only [Stress,Prod.forall,stressTarget,stressColumn,map_sum,map_add,map_smul,h.δb,h.J,h.Θ,
    named_first B h,named_third B h]

theorem named_trace (h : HasNames n M) (r : ℂ) :
    (∀ i, M.read (traceTarget n i) = r • M.read (traceColumn n i)) ↔
      (∀ α β β', M.T.δ α (M.T.bi M.T.R β β') =
        M.T.bi (fun μ => M.T.J μ α) β β' - (4 * r / 3 * eps α β) • M.T.lamb β') ∧
      (∀ α β β', M.T.bi (fun μ => M.T.J μ α) β β' - M.T.bi (fun μ => M.T.J μ β) α β' =
        (2 * r * eps α β) • M.T.lamb β') := by
  have e (x : ℂ) : r * (4 / 3 * x) = 4 * r / 3 * x := by ring
  have f (x : ℂ) : r * (2 * x) = 2 * r * x := by ring
  have diff (a b c : M.T.L) : a - b = c ↔ b = a - c := by
    rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm,eq_comm]
  simp only [Trace,Index,Sum.forall,Prod.forall,traceTarget,traceColumn,Sum.elim_inl,Sum.elim_inr,
    map_sub,map_smul,named_current h,named_axial h,h.δ,h.δb,h.φb,component,axial,lamb,smul_smul,e,f]
  exact and_congr (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => diff _ _ _) Iff.rfl

end SectorGap.Dipole

#print axioms SectorGap.Dipole.named_axial
#print axioms SectorGap.Dipole.named_fixed
#print axioms SectorGap.Dipole.named_first
#print axioms SectorGap.Dipole.named_third
#print axioms SectorGap.Dipole.named_stress
#print axioms SectorGap.Dipole.named_trace
