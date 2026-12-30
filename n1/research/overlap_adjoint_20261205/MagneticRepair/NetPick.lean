import NetParallel

/-!
# Literal ordered lists with the original first-passing test and identity default
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {d : ℕ} {w : Fin d → ℕ}
open scoped Classical
variable {W : Field w} {r s : ℝ} {F : Frames w} {L : List (Frames w)}
    {z t : Vertex w → ZMod 2}

def first (W : Field w) (r : ℝ) : List (Frames w) → Frames w
  | [] => fun _ => 1
  | f::l => if boundary W r f then f else first W r l

def hasFit (W : Field w) (r : ℝ) (L : List (Frames w)) :=
  ∃ f ∈ L, boundary W r f

theorem hasFit.cons (f : Frames w) :
    hasFit W r (f::L) ↔ boundary W r f ∨ hasFit W r L := by
  simp [hasFit]

theorem hasFit.append (L K : List (Frames w)) :
    hasFit W r (L++K) ↔ hasFit W r L ∨ hasFit W r K := by
  simp only [hasFit,List.mem_append,or_and_right,exists_or]

theorem first_pass (p : hasFit W r L) :
    first W r L ∈ L ∧ boundary W r (first W r L) := by
  induction L with
  | nil => simp [hasFit] at p
  | cons f L ih =>
    rw [hasFit.cons] at p
    rw [first]
    split_ifs with h
    · exact ⟨List.mem_cons_self,h⟩
    obtain ⟨a,b⟩ := ih (p.resolve_left h)
    exact ⟨List.mem_cons_of_mem _ a,b⟩

theorem first_append (L K : List (Frames w)) :
    first W r (L++K) = if hasFit W r L then first W r L else first W r K := by
  induction L with
  | nil => simp [hasFit]
  | cons f L ih =>
    rw [List.cons_append,first,first,ih,hasFit.cons]
    by_cases h : boundary W r f <;> simp [h]

def variants (F : Frames w) : List (Frames w) :=
  (univ.filter (parallel (w:=w))).toList.map fun a => turn a F

def ordered (L : List (Frames w)) := L.flatMap variants

theorem in_variants {G : Frames w} :
    G ∈ variants F ↔ ∃ a, parallel a ∧ turn a F = G := by
  simp [variants]

theorem in_ordered (p : F ∈ L) : F ∈ ordered L :=
  List.mem_flatMap.mpr ⟨F,p,in_variants.mpr ⟨0,parallel.zero w,turn_zero F⟩⟩

theorem variant_hit (q : parallel z) :
    hasFit (flip z W) r (variants F) ↔ hasFit W r (variants F) := by
  constructor
  · rintro ⟨f,u,h⟩
    obtain ⟨t,a,rfl⟩ := in_variants.mp u
    refine ⟨turn (z+t) F,in_variants.mpr ⟨_,q.add a,rfl⟩,?_⟩
    rw [turn_add,←test_turn z,turn_twice]
    exact h
  rintro ⟨f,u,h⟩
  obtain ⟨t,a,rfl⟩ := in_variants.mp u
  refine ⟨turn (z+t) F,in_variants.mpr ⟨_,q.add a,rfl⟩,?_⟩
  rwa [turn_add,test_turn]

theorem first_orbit (p : hasFit W r (variants F)) (h : 2 ≤ d) (hr : r < 1) (q : parallel z)
    {i : Fin d} {x y : Vertex w} (e : forward i x y) :
    pureLink (first (flip z W) r (variants F)) x y =
      flip z (pureLink (first W r (variants F))) x y := by
  obtain ⟨u,b⟩ := first_pass p
  obtain ⟨v,c⟩ := first_pass ((variant_hit q).mpr p)
  obtain ⟨a,l,g⟩ := in_variants.mp u
  obtain ⟨a',l',g'⟩ := in_variants.mp v
  rw [←g] at b ⊢
  rw [←g'] at c ⊢
  rw [←turn_link,←turn_add]
  refine orbit_unique h hr l' (q.add l) c ?_ e
  rwa [turn_add,test_turn]

theorem chosen_covariant (p : hasFit W r (ordered L)) (h : 2 ≤ d) (hr : r < 1)
    (q : parallel z) {i : Fin d} {x y : Vertex w} (e : forward i x y) :
    pureLink (first (flip z W) r (ordered L)) x y = flip z (pureLink (first W r (ordered L))) x y := by
  induction L with
  | nil => simp [hasFit,ordered] at p
  | cons f L ih =>
    have g : ordered (f::L) = variants f ++ ordered L := List.flatMap_cons
    rw [g,hasFit.append] at p
    rw [g,first_append,first_append (W:=W),variant_hit q]
    by_cases a : hasFit W r (variants f)
    · rw [if_pos a,if_pos a]
      exact first_orbit a h hr q e
    rw [if_neg a,if_neg a]
    exact ih (p.resolve_left a)

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.hasFit.cons
#print axioms XuGap.MagneticGrid.FixedNet.hasFit.append
#print axioms XuGap.MagneticGrid.FixedNet.first_pass
#print axioms XuGap.MagneticGrid.FixedNet.first_append
#print axioms XuGap.MagneticGrid.FixedNet.in_variants
#print axioms XuGap.MagneticGrid.FixedNet.in_ordered
#print axioms XuGap.MagneticGrid.FixedNet.variant_hit
#print axioms XuGap.MagneticGrid.FixedNet.first_orbit
#print axioms XuGap.MagneticGrid.FixedNet.chosen_covariant
