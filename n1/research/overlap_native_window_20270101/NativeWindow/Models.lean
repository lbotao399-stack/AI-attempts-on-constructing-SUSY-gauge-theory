import NativeWindow.Selections
import NativeWindow.Labels
import LatticeDag.Split.Charges.List

/-! Keep the identical physical side, grids, normalization and profiles. Preserve the plus coefficient even at small periods. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}

def auxiliary (X : LatticeGap.Xi.Auxiliary P) (p : Tendsto m atTop atTop) :
    LatticeGap.Xi.Auxiliary (program P m p) where
  d := X.d
  d_pos := X.d_pos
  lattice := X.lattice
  lattice_side := X.lattice_side
  Z := X.Z
  Z_pos := X.Z_pos
  R0 := truncate X.R0 m
  R0_massless e := congrArg (fun R => truncate R m) (X.R0_massless e)
  f := X.f
  g := X.g
  f_nonneg := X.f_nonneg
  g_nonneg := X.g_nonneg
  f_int := X.f_int
  g_int := X.g_int
  sep := X.sep

def fields (o : Ordered.Fields P) (p : Tendsto m atTop atTop) :
    Ordered.Fields (program P m p) where
  R := truncate o.R m
  R0 := truncate o.R0 m
  z := scalar m o.z
  z0 := scalar m o.z0

theorem six {c : ℂ} (h : v.val = c • classicalZero.mkQ LatticeGap.Xi.plusRaw) :
    v ∈ Label.dim 6 := by
  have q : v = c • LatticeDag.NameList.plusLabel := Subtype.ext h
  rw [q]
  exact Submodule.smul_mem _ c LatticeDag.NameList.plusLabel_dim

theorem plus (a : Rising 6 m) (h : PlusClause X) : PlusClause (auxiliary X a.2.2) := by
  obtain ⟨c,hc,w,e,g⟩ := h
  refine ⟨c,hc,w,e,fun i N => ?_⟩
  exact (a.preserve X.R0 (six e) i N).trans (g i N)

theorem ordered_notes (a : Tendsto m atTop atTop) (o : Ordered.Fields P)
    (B : Notes P.tr) :
    (fields o a).notes (notes B m) = notes (o.notes B) m := rfl

end NativeWindow

#print axioms NativeWindow.six
#print axioms NativeWindow.plus
#print axioms NativeWindow.ordered_notes
