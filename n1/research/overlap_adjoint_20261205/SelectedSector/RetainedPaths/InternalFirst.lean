import SignedRows.LocalSolution

/-! Simultaneous first and second power control of the same internal matrix after undoing the physical endpoint factors. The first power is needed only for the long sends. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths ActualFiniteSU2OverlapU01 OriginalActualThreeListArgumentMatrices948
variable {Ω F G J : Type} [Fintype F] [Fintype G] [Fintype J]
  [DecidableEq F] [DecidableEq G] [DecidableEq J] {α c R : ℝ}
  {V : Transfer Ω F G J} {T : Ω → Matrix J J ℂ}
  {Q : Ω → Matrix (F ⊕ G) J ℂ}
  {X : Paths Ω α (F ⊕ G) J} {B : Paths Ω α F F} {AF : Paths Ω α J F}
  {AG : Paths Ω α J G} {t : J → ℝ}
  {A₀ : Ω → Matrix J (F ⊕ G) ℂ} {D : Ω → Matrix (F ⊕ G) J ℂ}
  {W : Paths Ω α (F ⊕ G) J} {E : Paths Ω α J J} {q : ℝ}

variable {m : ℕ} [NeZero m] [MeasurableSpace Ω] {U : Ω → Config m}
    {xf : F → Site m} {yg : G → Site m} {zj : J → Site m}

omit [DecidableEq F] [DecidableEq G] [DecidableEq J] [MeasurableSpace Ω] in
theorem first_power (dc : 1 ≤ c) (p : 0 < R)
    (a : B.both c) (f : weighted AF.price t (fun _ => 1) (c*R))
    (hh : weighted X.price (Sum.elim (fun _ => 1) (fun _ => R^4)) t (2*c)) :
    ((B.mul (X.upper.scale (R:ℂ))).mul AF).both (2*c^3*R^2) := by
  have h : weighted ((B.mul (X.upper.scale (R:ℂ))).mul AF).price
      (fun _ => 1) (fun _ => 1) (2*c^3*R^2) := by
    rw [Paths.mul_price,Paths.mul_price,show 2*c^3*R^2 = c*(R*(2*c))*(c*R) by ring]
    exact ((uniform a (zero_le_one.trans dc)).product (hh.split.1.scale p.le)).product f
  constructor
  · intro i
    simpa only [Paths.row,mul_one] using h.row i
  · intro i
    simpa only [Paths.row,Paths.transpose_price,Matrix.transpose_apply,mul_one] using h.col i

theorem both_ends
    (ha : 0 ≤ α) (p : 0 < R) (dc : 1 ≤ c) (cmp : Resolves V.projection A₀ Q)
    (a : scaledInputs V T t R c B AF AG) (w : weightedDefect V T t R c q D W E)
    (u : localData U xf xf B) (f : localData U zj xf AF) (g : localData U zj yg AG)
    (seed : localData U (Sum.elim xf yg) zj W) (err : localData U zj zj E) :
    ∃ C, Resolves V.projection V.compressed C ∧
      ∃ L : localEnds U xf yg α (2*c^3/R^3) (4*c^4) V C, L.internal.both (2*c^3*R^2) := by
  have lt : q < 1 := lt_of_le_of_lt w.small (by norm_num)
  have h := series_resolves w.right lt ha cmp (scaled_action R T cmp) w.seed w.error
  obtain ⟨hh,sq⟩ := series_cap w.right lt w.small dc w.left w.seedSquare w.errorSquare
  obtain ⟨i,j,k⟩ := restored_matrices ha p h a
  have z := seed.mul (err.series w.right lt)
  refine ⟨_,restore_resolves p h,⟨_,_,_,internal_caps sq p dc a.graph a.fine,
    (particle_caps hh p dc a.fine).2,(hole_caps hh p dc a.graph a.coarse).1,i,j,k,
    (u.mul (z.upper.scale _)).mul f,z.lower.mul f,(u.mul (z.upper.scale _)).mul g⟩,?_⟩
  exact first_power dc p a.graph a.fine hh

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.first_power
#print axioms XuGap.RetainedPaths.both_ends
