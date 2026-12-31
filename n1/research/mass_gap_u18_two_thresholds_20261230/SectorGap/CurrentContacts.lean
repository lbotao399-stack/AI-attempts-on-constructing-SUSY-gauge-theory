import SectorGap.NamedColumn
import SectorGap.ContactBridge

/-!
# Plain and ordered measurements of the fixed current

The exact bridge includes both S,T columns, the actual time reflection
and the signed plateau. The tests may carry lower fields, including the
stress. Contact terms between different insertions are untouched.
-/

noncomputable section
open GoT LatticeGap LatticeDag BoundsSplit NameList Symmetry
open ChargeCalibration LatticeSymm
namespace SectorGap.FiniteCell

theorem basis_dim (j : Fin 2) (μ : Fin 4) (i : Fin 2) :
    basis j μ i ∈ Label.dim 7 := by
  fin_cases j
  · exact currentS_dim _ _
  exact currentT_dim _ _

theorem bar_dim (j : Fin 2) (μ : Fin 4) (i : Fin 2) :
    barred j μ i ∈ Label.dim 7 :=
  neg_mem (Submodule.smul_mem _ _ (lrefl_dim _ (basis_dim j μ i)))

theorem adjoint_dim (s t : ℂ) (μ : Fin 4) (i : Fin 2) :
    adjoint (current s t) μ i ∈ Label.dim 7 :=
  neg_mem (Submodule.smul_mem _ _ (lrefl_dim _ (current_dim s t μ i)))

variable {tr : Trajectory} {X : FluxTest.Box tr} {p : Frame} {w : Direction}
    {s t : ℂ}

theorem entry (h : X.U = current s t) (k : X.Ub = adjoint X.U)
    (i N : ℕ) (α : Fin 2) (ν : Fin 4) :
    X.entry i N α ν = Ordered.wordO X.D.R (Ordered.meanO X.D.R) i N
      [(X.Ub ν α,LatticeGap.Xi.partialT ν X.h),(X.U 0 α,X.g)] := by
  rw [← Ordered.corrAO_eq]
  have e : X.entry i N α ν = LatticeGap.Xi.corrA X.D.R i N
      [(X.Ub ν α,LatticeGap.Xi.partialT ν X.h),(X.U 0 α,X.g)] := by
    unfold FluxTest.Box.entry Renormalization.corr LatticeGap.Xi.corrA
    simp [List.ofFn_succ]
  rw [e]
  apply LocalOrder.covered X.D.R (show 7 ≤ 8 by decide)
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  rintro _ (rfl|rfl)
  · rw [k,h]
    exact adjoint_dim _ _ _ _
  rw [h]
  exact current_dim _ _ _ _

/-- The only dimension tests needed beyond the current basis. -/
structure Low (t : Tests) : Prop where
  outside : ∀ u, (t.conservation u).outside.1 ∈ Label.dim 8
  left : ∀ u, (t.derivative u).left.1 ∈ Label.dim 8
  right : ∀ u, (t.derivative u).right.1 ∈ Label.dim 8
  l : ∀ u, (t.contact u).l.1 ∈ Label.dim 8
  r : ∀ u, (t.contact u).r.1 ∈ Label.dim 8

variable (X) (i N : ℕ)

def plainDiv (u : Divergence) (j : Fin 2) :=
  u.coeff * ∑ ν, LatticeGap.Xi.corrA X.D.R i N
    [(basis j ν u.spin,LatticeGap.Xi.partialT ν u.f),u.outside]

def plainRight (u : Derivative) :=
  u.coeff * LatticeGap.Xi.corrA X.D.R i N
    [u.left,(u.right.1,LatticeGap.Xi.partialT u.coord u.right.2)]

def plainNested (u : Nested) (j k : Fin 2) :=
  u.coeff * ∑ μ, ∑ ν, LatticeGap.Xi.corrA X.D.R i N
    [u.l,(barred j μ u.outer,LatticeGap.Xi.partialT μ u.h),
      (basis k ν u.inner,LatticeGap.Xi.partialT ν u.g),u.r]

def ordinary (p : Frame) (t : Tests) : Readings :=
  let a (j k) := (p.r:ℂ)^2 * ∑ u, plainNested X i N (t.contact u) j k
  ⟨(p.r:ℂ) * ∑ u, plainDiv X i N (t.conservation u) 0,
   (p.r:ℂ) * ∑ u, plainDiv X i N (t.conservation u) 1,
   (p.r:ℂ) * ∑ u, plainRight X i N (t.derivative u),
   a 0 0, a 0 1, a 1 0, a 1 1⟩

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.basis_dim
#print axioms SectorGap.FiniteCell.bar_dim
#print axioms SectorGap.FiniteCell.adjoint_dim
#print axioms SectorGap.FiniteCell.entry
