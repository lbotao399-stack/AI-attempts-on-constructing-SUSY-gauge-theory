import SignedRows.LocalTransfer
import SignedRows.ClassSupport

/-! Both exact projected equations and one measured local expansion of the physical signed coefficients on the same chart. -/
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

theorem weighted_local
    (ha : 0 ≤ α) (p : 0 < R) (dc : 1 ≤ c) (cmp : Resolves V.projection A₀ Q)
    (a : scaledInputs V T t R c B AF AG) (w : weightedDefect V T t R c q D W E)
    (u : localData U xf xf B) (f : localData U zj xf AF) (g : localData U zj yg AG)
    (seed : localData U (Sum.elim xf yg) zj W) (err : localData U zj zj E) :
    ∃ C, Resolves V.projection V.compressed C ∧
      Nonempty (localEnds U xf yg α (2*c^3/R^3) (4*c^4) V C) := by
  have lt : q < 1 := lt_of_le_of_lt w.small (by norm_num)
  have h := series_resolves w.right lt ha cmp (scaled_action R T cmp) w.seed w.error
  obtain ⟨hs,hc⟩ := series_cap w.right lt w.small dc w.left w.seedSquare w.errorSquare
  exact ⟨_,restore_resolves p h,local_restored ha p dc h a hs hc u f g
    (seed.mul (err.series w.right lt))⟩

variable {Pplus J₀ Pc Pminus P : Paths Ω α F F} {rp rm sj v : ℝ}

theorem weighted_layers
    (ha : 0 ≤ α) (p : 0 < R) (dc : 1 ≤ c) (cmp : Resolves V.projection A₀ Q)
    (a : scaledInputs V T t R c B AF AG) (w : weightedDefect V T t R c q D W E)
    (u : localData U xf xf B) (f : localData U zj xf AF) (g : localData U zj yg AG)
    (seed : localData U (Sum.elim xf yg) zj W) (err : localData U zj zj E)
    (labels : localArguments U xf Pplus J₀ Pc Pminus P)
    (arg : ArgumentBounds Pplus J₀ Pc Pminus P rp rm sj v)
    (pc : ∀ x, Pc.read x = 1 - P.read x) :
    ∃ C, Resolves V.projection V.compressed C ∧
      ∃ L : physicalLayers α (max (rp*sj+rm) (max v 1)*(2*c^3/R^3))
        (2*(2*((rm+(v+1))*(2*(4*c^4))*(rp*sj+(v+1)))))
        V C Pplus.read J₀.read Pminus.read P.read,
      localData U (slotSite xf) (Sum.elim yg yg) L.opened ∧
      localData U (slotSite xf) (slotSite xf) L.paired := by
  obtain ⟨C,h,⟨k⟩⟩ := weighted_local ha p dc cmp a w u f g seed err
  have d0 := zero_le_one.trans dc
  have b : 1 ≤ 4*c^4 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ dc)
  exact ⟨C,h,k.layers ha b (by positivity) labels arg pc⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.weighted_local
#print axioms XuGap.SignedRows.weighted_layers
