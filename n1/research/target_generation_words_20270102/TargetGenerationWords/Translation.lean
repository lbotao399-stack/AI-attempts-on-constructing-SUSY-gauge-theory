import TargetGenerationWords.Error
import TargetReconstruction.MomentumFromLower.PassA

/-! A single time translation acts on the replacement region and on every test, including all spectators. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
def slide (t : ℝ) := Homeomorph.subRight (-t • e₃)

def region (t : ℝ) (U : Set Space) := (slide t) ⁻¹' U

theorem region_closure (t : ℝ) (U : Set Space) :
    closure (region t U) = region t (closure U) := ((slide t).preimage_closure U).symm

theorem region_inverse (t : ℝ) (U : Set Space) :
    region (-t) (region t U) = U := by
  ext x
  change x - (- -t • e₃) - (-t • e₃) ∈ U ↔ _
  simp

theorem slide_mem {t : ℝ} {f : Test} {x : Space} (a : x ∈ tsupport (Energy.move t f)) :
    slide t x ∈ tsupport f := move_supp a

theorem disjoint_back {α : Type} (t : ℝ) {w : Word α} (b : Disjoined w) :
    Disjoined (back t w) := by
  constructor
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact compact_move (b.1 _ hp) t
  · unfold Periodic.back
    rw [List.pairwise_map]
    exact b.2.imp fun a => Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp a (slide_mem hx) (slide_mem hy)

theorem beside_back {α : Type} (t : ℝ) {U : Set Space} {w : Word α} (a : Beside U w) :
    Beside (region t U) (back t w) := by
  refine ⟨disjoint_back t a.1,fun e he => ?_⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  rw [region_closure]
  exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (a.2 p hp) hx (slide_mem hy)

theorem inside_back {M : Submodule ℂ V} (t : ℝ) {U : Set Space} {w : Word V}
    (a : Inside M U w) : Inside M (region t U) (back t w) := by
  refine ⟨disjoint_back t a.1,fun e he => ?_,fun e he => ?_⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact a.2.1 p hp
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact fun _ hy => a.2.2 p hp (slide_mem hy)

theorem translate (a : Words.SmearedLaws W) (t : ℝ) {w : Word V} (b : Disjoined w) :
    W (back t w) = W w := by
  refine a.translation (-t • e₃) _ _ b ?_
  clear b
  induction w with
  | nil => exact .nil
  | cons x w ih =>
    refine .cons ⟨rfl,fun z => ?_⟩ ih
    exact (shift_apply _ _ _).trans (by rw [add_sub_cancel_right])

end
end TargetGenerationWords

#print axioms TargetGenerationWords.slide
#print axioms TargetGenerationWords.region
#print axioms TargetGenerationWords.region_closure
#print axioms TargetGenerationWords.region_inverse
#print axioms TargetGenerationWords.slide_mem
#print axioms TargetGenerationWords.disjoint_back
#print axioms TargetGenerationWords.beside_back
#print axioms TargetGenerationWords.inside_back
#print axioms TargetGenerationWords.translate
