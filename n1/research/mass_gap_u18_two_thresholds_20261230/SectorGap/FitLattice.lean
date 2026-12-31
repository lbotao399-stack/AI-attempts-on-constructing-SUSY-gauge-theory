import SectorGap.FitBranches
import SectorGap.FitDetRows
import SectorGap.FitParity
import SectorGap.WordTransfer
import LatticeDag.XiTransfer

/-!
# The common P and A test on lattice labels

The hypothesis Paired needs the two lattices and one schedule of
calibrated columns per selection. Extraction in Expansion is numerical.
A step of the test can compare rows from both lattices at once.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.RingSplit.FreeModel
open Handoff

variable {P : Programme} {X : Auxiliary P} {s : Selection P.R}
  {q e : ℕ → ℕ} {o : Ops} {n : ℕ}

def lattice (X : Auxiliary P) (s : Selection P.R) (q e : ℕ → ℕ)
    (a : stage) : Words Label
  | .A => corr0 X (s.p (q a.1)) (s.c (e a.2))
  | .P => X.corr (s.p (q a.1)) (s.c (e a.2))

def rate (n m k : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  r j ^ (((k : ℝ) + 2 - n - m) / 2 - 1 / 10)

def columns (T : Table n) (i : Fin (dimF n)) : Label := T.x i

def AtScales (X : Auxiliary P) (s : Selection P.R) (t : ∀ n, Table n)
    (q e : ℕ → ℕ) (r : ℕ → ℝ) : Prop :=
  ∀ n m k : ℕ, Even (n+m+k) → ∀ v ∈ Label.dim n, ∀ w ∈ Label.dim m,
    (Symmetry.lpar v = v ∨ Symmetry.lpar v = -v) →
    (Symmetry.lpar w = w ∨ Symmetry.lpar w = -w) →
    ∀ p : Profiles, ScalarRows X.d (lattice X s q e) r (rate n m k r) p v w (columns (t k))

def Expansion (X : Auxiliary P) (s : Selection P.R) (t : ∀ n, Table n) : Prop :=
  ∀ q e : ℕ → ℕ, StrictMono q → StrictMono e → Converges X s q e →
    ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧ AtScales X s t q e r

def Paired (X : Auxiliary P) : Prop :=
  ∀ s : Selection P.R, ∃ t : ∀ n, Table n, Tables X s t ∧ Expansion X s t

variable {ω ν : Word (P.limit s).T.L → ℂ}

abbrev target (s : Selection P.R) (ω ν : Word (P.limit s).T.L → ℂ) : Words Label :=
  pullback (P.limit s).read (laws ω ν)

theorem limits (a : IsLimit0 X s q e ω) (b : IsLimitP X s q e ν) :
    Limits X.d (lattice X s q e) (target s ω ν) := by
  intro g l h
  cases g with
  | A =>
    apply to_limit.mp
    exact a l h
  | P =>
    apply in_tails
    exact b l h

theorem further (lim : Limits X.d (lattice X s q e) (target s ω ν))
    {u v : ℕ → ℕ} (hu : StrictMono u) (hv : StrictMono v) :
    Limits X.d (lattice X s (q ∘ u) (e ∘ v)) (target s ω ν) := by
  intro g l h
  refine ((lim g l h).comp (thin hu hv)).congr (fun a => ?_)
  cases g <;> simp only [lattice,Function.comp_apply,along]

set_option maxHeartbeats 800000 in
theorem front_limit (H : Chart X s o) (z : Slice X s q e)
    (hq : StrictMono q) (he : StrictMono e)
    (lim : Limits X.d (lattice X s q e) (target s ω ν)) :
    LinearFront X.d (target s ω ν) := by
  intro g l f h
  cases g with
  | A =>
    let b : Front := ⟨f,l,h⟩
    refine ⟨H.A b,fun v => ?_⟩
    exact tendsto_nhds_unique (lim .A ((v,f) :: l) h) ((H.lim b v).comp (thin hq he))
  | P =>
    let b : Slot X.d := ⟨[],l,f,h⟩
    refine ⟨z.p b,fun v => ?_⟩
    exact tendsto_nhds_unique (lim .P ((v,f) :: l) h) (z.lim b v)

theorem column_sum (T : Table n) (c : Coeff (dimF n)) :
    (↑(∑ k, c k • T.x k) : Label) = ∑ k, c k • columns T k := by
  change (Label.dim n).subtype _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

#print axioms SectorGap.Fit.limits
#print axioms SectorGap.Fit.further
#print axioms SectorGap.Fit.front_limit
#print axioms SectorGap.Fit.column_sum
end SectorGap.Fit
