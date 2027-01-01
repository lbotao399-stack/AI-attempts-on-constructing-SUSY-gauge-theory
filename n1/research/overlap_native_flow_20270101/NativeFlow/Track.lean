import NativeFlow.Radii

/-! A consecutive list of actual ratios. Both end indices are part of the predicate. Neither a pivot test nor abstract equivariance supplies these equalities. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
variable {ι : Type} [Fintype ι] {d : ℕ}
variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {R W : List (Layer V d)}

inductive Track (tr : Trajectory) (w : Width) :
    ℕ → ℕ → List (Layer V d) → Prop where
  | stop (s) : Track tr w s s []
  | next {s N} {S : Layer V d} {R : List (Layer V d)}
      (space : S.spacing = mesh tr s / mesh tr (s+1))
      (profile : S.ratio = radius tr w (s+1) / radius tr w s)
      (tail : Track tr w (s+1) N R) : Track tr w s N (S :: R)

theorem Track.duration (h : Track tr w s N R) : s + R.length = N := by
  induction h with
  | stop => simp
  | next _ _ _ ih => simp only [List.length_cons]; omega

theorem Track.join (h : Track tr w r q R) (k : Track tr w q N W) :
    Track tr w r N (R ++ W) := by
  induction h with
  | stop => exact k
  | next a b _ ih => exact .next a b (ih k)

theorem Track.space (h : Track tr w s N R) :
    mesh tr s = stretch R * mesh tr N := by
  induction h with
  | stop => simp [stretch]
  | @next s N S R a _ _ ih =>
    change mesh tr s = S.spacing * stretch R * mesh tr N
    rw [a,mul_assoc,← ih,div_mul_cancel₀ _ (mesh_ne _ _)]

theorem Track.lengths (h : Track tr w s N R) :
    (R.map Layer.ratio).prod * radius tr w s = radius tr w N := by
  induction h with
  | stop => simp
  | @next s N S R _ b _ ih =>
    rw [List.map_cons,List.prod_cons,b,mul_comm (_ / _),mul_assoc,
      div_mul_cancel₀ _ (radius_ne _ _ _),ih]

theorem Track.reference (h : Track tr w r q R) (x : Rows V ι d) :
    atReference R (mesh tr r) ι x = (mesh tr q ^ 4)⁻¹ • path ι R x :=
  true_scale R h.space x

theorem Track.output (h : Track tr w s N R) (x : Rows V ι d) :
    (mesh tr N ^ 4)⁻¹ • flowing R ι x =
      (mesh tr s ^ 4)⁻¹ • (path ι R).symm x := by
  rw [seven,smul_smul,h.space,mul_pow,mul_inv_rev]

end NativeFlow

#print axioms NativeFlow.Track.duration
#print axioms NativeFlow.Track.join
#print axioms NativeFlow.Track.space
#print axioms NativeFlow.Track.lengths
#print axioms NativeFlow.Track.reference
#print axioms NativeFlow.Track.output
