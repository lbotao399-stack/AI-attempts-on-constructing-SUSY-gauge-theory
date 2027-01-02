import PhysicalComparison.PerimeterSquare

/-! Recover the coarse root and the full lift from one physical vertex and four block quotient labels. No oddness or period lower bound is used. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor anchorInjective)
open ActualRepairCompatiblePair851 (fineCenter)
open AxialSupply (Box lift site curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m] {P W : ℕ} (R : ℕ)
    (hl : 0 < l) (h : P ≤ W*l)
local notation "root" => fineCenter l hl (n:=l*m) rfl
local notation "Faces" => ActualOldRawPatchFace432 (lift R (p:=P))

theorem coordinate (u : Site m) (x : Box P) (i : Fin 4) :
    anchor (site R (root u) x) i + (R : ZMod (l*m)) =
      (((x i).val + (l:ℤ)*(anchor u i).val : ℤ) : ZMod (l*m)) := by
  rw [← projected,LiteralPatch.centers,torusShift,AxialCopies.root_at,lift]
  push_cast
  ring

theorem recover_pair {u v : Site m} {x y : Box P}
    (hc : copy h x = copy h y) (he : site R (root u) x = site R (root v) y) :
    u = v ∧ x = y := by
  have eq (i) : (x i).val / l = (y i).val / l := congrArg Fin.val (congrFun hc i)
  have hu : u = v := by
    apply anchorInjective
    funext i
    have e := (coordinate R hl u x i).symm.trans
      ((congrArg (fun s => anchor s i + (R : ZMod (l*m))) he).trans (coordinate R hl v y i))
    have z := OccupiedCover.quotient_mod e
    have t : (l:ℤ) ≠ 0 := by exact_mod_cast hl.ne'
    rw [Int.add_mul_ediv_left _ _ t,Int.add_mul_ediv_left _ _ t,
      ← Int.natCast_ediv,← Int.natCast_ediv,eq i] at z
    simpa only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,add_right_inj] using z
  subst v
  refine ⟨rfl,?_⟩
  funext i
  apply Fin.ext
  have heq := congrArg (fun z => z % l) (same_residue R _ he i)
  simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right l m)] at heq
  have hx := Nat.mod_add_div (x i).val l
  rw [heq,eq i,Nat.mod_add_div] at hx
  exact hx.symm

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.coordinate
#print axioms XuGap.PhysicalComparison.recover_pair
