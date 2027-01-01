import ChargeLimit.APEntries
import ChargeLimit.APSite
import ChargeLimit.APRotation

/-! One real profile in one direction with the normalized color generator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N}

def probe (i : Fin 4) (f : Sites N) : Tree.Links N :=
  fun a j x => if a = 2 ∧ j = i then f x else 0

lemma probe_eq (i j : Fin 4) (f : Sites N) (t : ℝ) (x : Lattice N) :
    Tree.lift (probe i f) t (x,j) = Tree.axis 2 (if j = i then f x else 0) t := by
  simp [Tree.lift,Tree.chart,probe,Tree.axis,Adapter.old,arc_zero,
    show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]

def first (f : Sites N) := dye (fun x => (f x : ℂ)) L
def second (f : Sites N) := dye (fun x => (↑(f x ^ 2 / 2 : ℝ) : ℂ)) (L * L)

lemma painted_jet (f : Sites N) :
    Jet (fun t => paint (fun x => rotation (f x) t)) 1 (first f) (second f) := by
  rw [← paint_one N]
  apply of_entries
  intro p q
  simp only [first,second,dye,paint,of_apply]
  split_ifs
  · simpa only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul] using
      entries (color_jet (f p.1)) p.2.2 q.2.2
  exact Jet.const (0:ℂ)

lemma shift_jet (cut : Lattice N) (i : Fin 4) (f : Sites N) :
    Jet (fun t => hopping cut (Tree.lift (probe i f) t) i) (T cut i)
      (first f * T cut i) (second f * T cut i) := by
  have h := (painted_jet f).mul (Jet.const (T cut i))
  simp only [Matrix.one_mul,Matrix.mul_zero,add_zero] at h
  simp only [shift cut (Tree.lift _ _),probe_eq,if_true]
  exact h

end ChargeLimit.Screening
