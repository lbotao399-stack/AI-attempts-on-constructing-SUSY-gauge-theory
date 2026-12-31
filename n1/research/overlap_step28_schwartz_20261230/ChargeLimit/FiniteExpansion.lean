import ChargeLimit.OrderedMoments

/-! Evaluate one bounded-order observable from a fixed finite list of
ordinary compact words. The expansion is chosen before the Euclidean
data are specified. Every valid expansion gives the same result. -/
noncomputable section
open Paper
namespace ChargeLimit.Ordered
open Physical Moment

structure Atom (n : ℕ) where
  arity : ℕ
  short : arity ≤ n
  input : Input arity

abbrev Expansion (n : ℕ) := List (ℂ × Atom n)

namespace Expansion
variable {n : ℕ}

def polynomial (e : Expansion n) : Moment.Family :=
  (e.map fun p => p.1 • (fun T => product T p.2.input.word : Moment.Family)).sum

def number (D : Data) (e : Expansion n) : ℂ :=
  (e.map fun p => p.1 * p.2.input.evaluate D).sum

lemma number_eq {D : Data} {M : Functional} (h : Reads D n M) (e : Expansion n) :
    number D e = M (polynomial e) := by
  induction e with
  | nil => simp [number,polynomial]
  | cons p e ih =>
    simp only [number,polynomial,List.map_cons,List.sum_cons,map_add,map_smul,smul_eq_mul,
      (h p.2.short p.2.input).eq]
    rw [show (List.map (fun p : ℂ × Atom n => p.1 * p.2.input.evaluate D) e).sum =
      M (polynomial e) from ih]
    rfl

lemma polynomial_scale (z : ℂ) (e : Expansion n) :
    polynomial (e.map fun p => (z*p.1,p.2)) = z • polynomial e := by
  unfold polynomial
  induction e with
  | nil => simp
  | cons p e ih =>
    simp only [List.map_cons,List.sum_cons,smul_add,ih,smul_smul]

theorem exists_list {A : Moment.Family} (ha : A ∈ words n) :
    ∃ e : Expansion n, polynomial e = A := by
  induction ha using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨w,hc,hl,rfl⟩ := hw
    refine ⟨[(1,⟨w.length,hl,Input.ofWord hc⟩)],?_⟩
    simp [polynomial]
  | zero => exact ⟨[],by simp [polynomial]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x++y,by simp [polynomial]⟩
  | smul z _ _ hx =>
    obtain ⟨x,rfl⟩ := hx
    exact ⟨_,polynomial_scale z x⟩

end Expansion

def fixed {n : ℕ} {A : Moment.Family} (ha : A ∈ words n) : Expansion n :=
  (Expansion.exists_list ha).choose

lemma fixed_eq {n : ℕ} {A : Moment.Family} (ha : A ∈ words n) :
    Expansion.polynomial (fixed ha) = A := (Expansion.exists_list ha).choose_spec

def observe {n : ℕ} (D : Data) {A : Moment.Family} (ha : A ∈ words n) : ℂ :=
  Expansion.number D (fixed ha)

lemma Reads.observe {D : Data} {n : ℕ} {M : Functional} (h : Reads D n M)
    {A : Moment.Family} (ha : A ∈ words n) : Ordered.observe D ha = M A :=
  (Expansion.number_eq h (fixed ha)).trans (congrArg M (fixed_eq ha))

end ChargeLimit.Ordered
