import ChargeLimit.GXFourier
import ChargeLimit.GXRealize

/-! Recover the full matrix jet from projected site kernels. Only selected blocks need explicit derivative values. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Screening (mesh mesh_pos)
open Propagator (label)
variable {N : ℕ+} {q : Lattice N} {d : ℤ}
variable {p k' : Lattice N} {x y : ℂ}
variable {f : ℂ → ℂ → ℂ}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {P : Jet I J} {c : Root}

abbrev Piece (I J : Type) := Space → Space → Space → I → J → ℂ → ℂ → ℂ

def op (N : ℕ+) (j : Fin 4) (d : ℤ) (G : Piece I J) (x y : ℝ) :
    Mat (Lattice N × I) (Lattice N × J) :=
  of fun a b => extract a.1 b.1 j d
    (G (momentum a.1) (momentum b.1) (wave N j d) a.2 b.2) x y

structure Sampled (G : Piece I J) (P : Jet I J) (h : ℝ) : Prop where
  valid : ∀ v u w a b, Local (G v u w a b)
  swap : ∀ v u w a b x y, G v u w a b x y = G v u (-w) a b y x
  value : ∀ u w a b, G u u w a b 0 0 = P.base 1 h u a b
  plus : ∀ v u w a b, z 1 v = z 1 (u+w) → pos (G v u w a b) 0 = P.hop 1 h u w a b
  cross : ∀ u w a b, both (G u u w a b) = P.both 1 h u w a b

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma Sampled.minus {G : Piece I J} (hg : Sampled G P h) (a : I) (b : J)
    (he : z 1 v = z 1 (u+ -w)) :
    FiniteDet.minus (G v u w a b) = P.hop 1 h u (-w) a b := by
  rw [← hg.plus _ _ _ _ _ he,FiniteDet.minus,pos,
    show G v u w a b 0 = fun y => G v u (-w) a b y 0 from funext fun y => hg.swap ..]

lemma inverse_shift (N : ℕ+) (j : Fin 4) (d : ℤ) :
    (translate N j d).symm = translate N j (-d) := by
  ext a b
  simp [translate]

theorem Sampled.realize {G : Piece I J} (hg : Sampled G P h) (N : ℕ+) (j : Fin 4) (d : ℤ) :
    Realizes (op N j d G) P momentum (translate N j d) h (wave N j d) := by
  unfold Realizes
  apply assemble
  rintro ⟨p,a⟩ ⟨q,b⟩
  have hu := project (hg.valid (momentum p) (momentum q) (wave N j d) a b) p q j d
  simp only [op,flat,move,pair,slot,Matrix.of_apply,Equiv.refl_apply,inverse_shift]
  convert hu using 1
  · split
    · subst p
      exact (hg.value ..).symm
    rfl
  · split
    · subst p
      exact (hg.minus a b (by rw [wrap,wave_neg])).symm
    rfl
  · split
    · subst p
      exact (hg.plus _ _ _ _ _ (wrap ..)).symm
    rfl
  split
  · subst p
    exact (hg.cross ..).symm
  rfl

end ChargeLimit.VectorLoop.FiniteDet
