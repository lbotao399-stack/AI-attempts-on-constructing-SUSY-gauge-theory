import RetainedPaths.InternalFirst
import GroupedPaths.PairCap

/-! Retain the original particle, hole, comparison and inherited rows. The complement uses the identical internal paths with the sign reversed. -/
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
variable {Pplus J₀ Pc Pminus P : Paths Ω α F F} {rp rm sj v : ℝ}

omit [MeasurableSpace Ω] in
theorem complement_cost {M : Paths Ω α F F} (h : M.both (2*c^3*R^2))
    (dc : 1 ≤ c) (dr : 1 ≤ R) :
    M.both (3*c^3*R^2) ∧ (Paths.unit.add (M.scale (-1))).both (3*c^3*R^2) := by
  have mul := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 3) dc) (one_le_pow₀ (n := 2) dr)
  have z : (M.scale (-1)).both (2*c^3*R^2) := by
    simpa only [Paths.both,Paths.cap,Paths.row,Paths.transpose_price,Paths.scale_price,
      norm_neg,norm_one,one_smul] using h
  exact ⟨Paths.both_mono h (by linarith only [mul]),
    Paths.both_mono (Paths.add_both Paths.unit_both z) (by linarith only [mul])⟩

def openFactor (rp rm sj v c : ℝ) := max (rp*sj+rm) (max v 1)*(2*c^3)
def pairFactor (rp rm sj v c : ℝ) := max (rp*sj+rm) (max v 1)*(3*c^3)*(max (rp*sj) rm+v+1)
def squareFactor (rp rm sj v c : ℝ) := 2*(2*((rm+(v+1))*(2*(4*c^4))*(rp*sj+(v+1))))

theorem both_rows
    (ha : 0 ≤ α) (dr : 1 ≤ R) (dc : 1 ≤ c) (cmp : Resolves V.projection A₀ Q)
    (a : scaledInputs V T t R c B AF AG) (w : weightedDefect V T t R c q D W E)
    (u : localData U xf xf B) (f : localData U zj xf AF) (g : localData U zj yg AG)
    (seed : localData U (Sum.elim xf yg) zj W) (err : localData U zj zj E)
    (labels : localArguments U xf Pplus J₀ Pc Pminus P)
    (arg : ArgumentBounds Pplus J₀ Pc Pminus P rp rm sj v)
    (pc : ∀ x, Pc.read x = 1 - P.read x) :
    ∃ C, Resolves V.projection V.compressed C ∧
      ∃ L : physicalLayers α (openFactor rp rm sj v c/R^3) (squareFactor rp rm sj v c)
        V C Pplus.read J₀.read Pminus.read P.read,
      localData U (slotSite xf) (Sum.elim yg yg) L.opened ∧
      localData U (slotSite xf) (slotSite xf) L.paired ∧
      L.paired.both (pairFactor rp rm sj v c*R^2) := by
  have d0 := zero_le_one.trans dc
  have c0 := zero_lt_one.trans_le dr
  obtain ⟨C,sol,z,hz⟩ := both_ends ha c0 dc cmp a w u f g seed err
  have b : 1 ≤ 4*c^4 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ dc)
  obtain ⟨hm,hc,cm⟩ := other_price ha b z.internalCost
  obtain ⟨lm,lc⟩ := complement_cost hz dc dr
  have op := arg.open_cap (show 0 ≤ 2*c^3/R^3 by positivity) z.particleCost z.holeCost
  rw [← mul_div_assoc] at op
  refine ⟨C,sol,⟨_,_,op,pair_squares arg hm hc,?_,?_⟩,labels.opened z.particleLocal z.holeLocal,
    labels.paired z.internalLocal z.internalLocal.complement,?_⟩
  · intro x
    rw [open_read _ _ _ _ _ _ _ ha x (pc x),z.particleRead,z.holeRead]
    rfl
  · intro x
    rw [physical_pair_eq _ _ _ _ _ _ _ ha x (pc x) (cm x),z.internalRead]
  · unfold pairFactor
    rw [show max (rp*sj+rm) (max v 1)*(3*c^3)*(max (rp*sj) rm+v+1)*R^2 =
      max (rp*sj+rm) (max v 1)*(3*c^3*R^2)*(max (rp*sj) rm+v+1) by ring]
    exact arg.pair_both lm lc (by positivity)

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.complement_cost
#print axioms XuGap.RetainedPaths.openFactor
#print axioms XuGap.RetainedPaths.pairFactor
#print axioms XuGap.RetainedPaths.squareFactor
#print axioms XuGap.RetainedPaths.both_rows
