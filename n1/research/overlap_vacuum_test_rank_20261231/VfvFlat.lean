import VfvDiag

/-!
# Centered test differences force a constant one-point vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}
open Recon PointProfiles
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

theorem atom_cont (b : Built S G o M) (hk : Kernels κ) (w : Window) (V : Label) :
    Continuous (atom κ 1 w (M.read V) M.T.Ω) := by
  have e : atom κ 1 w (M.read V) M.T.Ω =
      (fieldMap b.fields (M.read V) M.T.Ω) ∘ plant κ w := by
    funext x
    simp only [atom,PointProfiles.fourth,one_pow,Complex.ofReal_one,one_smul,one_mul]
    rfl
  rw [e]
  exact (fieldMap b.fields (M.read V) M.T.Ω).continuous.comp (hk.2 w)

theorem atom_eq (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (V : Label) (h : x ∈ inside w) :
    atom κ 1 w (M.read V) M.T.Ω x = atOne (M := M) A V x := by
  have c : clock w x = x 0 := by rw [clock,min_eq_right h.2.le,max_eq_right h.1.le]
  have e : first 1 (site w x) = fun _ => x := by
    funext i
    change (1:ℝ) • (SmoothProfiles.space x + clock w x • e0) = x
    rw [one_smul,SmoothProfiles.space,c,sub_add_cancel]
  have r := one_field b hk a zero_lt_one V (site w x)
  rw [e] at r
  unfold atom
  rw [show PointProfiles.fourth 1 = 1 by simp [PointProfiles.fourth],one_smul]
  exact r

theorem common (hx : 0 < x 0) (hy : 0 < y 0) :
    ∃ w : Window, x ∈ inside w ∧ y ∈ inside w := by
  obtain ⟨l,p,e⟩ := exists_between (lt_min hx hy)
  obtain ⟨s,g⟩ := exists_gt (max (x 0) (y 0))
  have a := (lt_min_iff.mp e)
  have b := (max_lt_iff.mp g)
  exact ⟨⟨l,s,p,(a.1.trans b.1).le⟩,⟨a.1,b.1⟩,⟨a.2,b.2⟩⟩

theorem flat (pt : PointClauses S G o) (b : Built S G o M) (hk : Kernels κ)
    (a : PointField M.T κ A) (h : Invisible S o V) (hx : 0 < x 0) (hy : 0 < y 0) :
    atOne (M := M) A V x = atOne (M := M) A V y := by
  obtain ⟨w,l,r⟩ := common hx hy
  rw [← atom_eq b hk.1 a V l,← atom_eq b hk.1 a V r]
  refine ext_inner_left ℂ fun u => ?_
  exact constant (continuous_const.inner (𝕜 := ℂ) (atom_cont b hk w V))
    (weak_zero pt b hk a h w u) x l y r

#print axioms VacuumTestsFree.atom_cont
#print axioms VacuumTestsFree.atom_eq
#print axioms VacuumTestsFree.common
#print axioms VacuumTestsFree.flat
end VacuumTestsFree
