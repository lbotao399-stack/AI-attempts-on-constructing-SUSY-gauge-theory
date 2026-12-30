import SignedRows.LocalEnds
import SignedRows.WeightedTransfer

/-! The actual scaled inverse gives the local internal and open matrices. Both the read restrictions and the numerical bounds refer to these same matrices. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths Matrix ActualFiniteSU2OverlapU01
variable {Ω F G J : Type} [Fintype F] [Fintype G] [Fintype J]
  [DecidableEq F] [DecidableEq G] [DecidableEq J] {α c R : ℝ}
  {V : Transfer Ω F G J} {T : Ω → Matrix J J ℂ}
  {Q : Ω → Matrix (F ⊕ G) J ℂ}

variable {X : Paths Ω α (F ⊕ G) J} {B : Paths Ω α F F} {AF : Paths Ω α J F}
    {AG : Paths Ω α J G} {t : J → ℝ}

variable {A₀ : Ω → Matrix J (F ⊕ G) ℂ} {D : Ω → Matrix (F ⊕ G) J ℂ}
    {W : Paths Ω α (F ⊕ G) J} {E : Paths Ω α J J} {q : ℝ}

variable {m : ℕ} [NeZero m] [MeasurableSpace Ω] {U : Ω → Config m}
    {xf : F → Site m} {yg : G → Site m} {zj : J → Site m}

theorem local_restored (ha : 0 ≤ α) (p : 0 < R) (dc : 1 ≤ c)
    (inv : Resolves V.projection (scaledMap V T R) X.read)
    (a : scaledInputs V T t R c B AF AG)
    (hh : weighted X.price (Sum.elim (fun _ => 1) (fun _ => R^4)) t (2*c))
    (sq : relativeBoth X.price (Sum.elim (fun _ => 1) (fun _ => R^4)) t (4*c^2/R^2))
    (u : localData U xf xf B) (f : localData U zj xf AF) (g : localData U zj yg AG)
    (z : localData U (Sum.elim xf yg) zj X) :
    Nonempty (localEnds U xf yg α (2*c^3/R^3) (4*c^4) V (restored T R X.read)) := by
  obtain ⟨i,j,k⟩ := restored_matrices ha p inv a
  exact ⟨⟨_,_,_,internal_caps sq p dc a.graph a.fine,(particle_caps hh p dc a.fine).2,
    (hole_caps hh p dc a.graph a.coarse).1,i,j,k,
    (u.mul (z.upper.scale _)).mul f,z.lower.mul f,(u.mul (z.upper.scale _)).mul g⟩⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.local_restored
