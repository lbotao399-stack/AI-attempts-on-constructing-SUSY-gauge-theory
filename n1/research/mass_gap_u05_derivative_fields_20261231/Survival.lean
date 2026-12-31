import DerivativeFields.ProfileTests
import DerivativeFields.Reconstruction

/-! # What is lost at selection -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open XuGap.ActualFiniteSU2OverlapU01
variable {F : OneMap.Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ OneMap.Fam} {B : ℕ → Submodule ℂ OneMap.Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] OneMap.Fam}
open LatticeDag.Construct
variable {O : Selection P.R → Moves} {H : Selection P.R → Points} {Y : Ordered.Fields P}
open LatticeDag.BoundsSplit
variable {notes : Notes P.tr} {aux : LatticeGap.Xi.Auxiliary P}
variable {K : ℕ → Renormalization P.tr}
open LatticeOpen
open LatticeDag.Split hiding Fam
variable {names : FieldNodes.Names}
open Module LatticeDag.NameList
variable {t : Selection P.R → Mixture}

/-! The separate condition needed to keep every ordinary direction after selection. -/

def Retains (P : Programme) (Y : Ordered.Fields P) : Prop :=
  ∀ (s : Selection P.R) n, ¬ Drop (responses Y.R s n) (freeSize n)

theorem retention_iff (h : Complete P.R A)
    (hn : Ordered.Near P.tr (corrA P.R) (corrAO Y.R))
    (w : LatticeOpen.Words P O Y H) :
    Retains P Y ↔ ∀ s n, invisible P.R A n = FieldNodes.null (H s) ⊓ Label.dim n := by
  refine forall_congr' fun s => forall_congr' fun n => ?_
  have h₀ := invisible_le h.admitted hn (w.smooth s) w.words n
  have e := free_exact_iff (w.smooth s) w.words n
  have hu := (free_iff (w.smooth s) w.words n).mpr
    (equations h.admitted h.upper hn w.smooth w.words s n)
  constructor
  · intro a
    exact Submodule.eq_of_le_of_finrank_le h₀
      ((e.mp ⟨hu,a⟩).symm.le.trans (h.count n).ge)
  intro a
  apply (e.mpr _).2
  rw [← h.count, a]

theorem fixed_exact (h : Complete P.R A)
    (hn : Ordered.Near P.tr (corrA P.R) (corrAO Y.R))
    (a : Retains P Y) (O : Selection P.R → Moves) : ExactNull P O Y := by
  intro G w s n
  rw [← h.count, (retention_iff h hn w).mp a s n]

theorem fixed_nodes {L : Fin 4 → Module.End ℂ Label} {hd : ∀ μ, Raises (L μ)}
    (h : Complete P.R A) (u : Uniform P A L hd)
    (l : SmallLattice P O notes aux names Y) (ch : Energy.Choice P.tr)
    (g : Grid notes) (c : FieldNodes.ClosedLeaves)
    (a : Retains P Y) (r : Remaining P O names Y) :
    let O' := install O (fun _ => L) (fun _ => hd)
    ∃ G t, LatticeOpen.Theories P O' names Y G t ∧
      LatticeFacts P ⟨opsOf O', G⟩ ∧ Nodes (withLimit P t) := by
  obtain ⟨k,d,-⟩ := u.at_lattice l
  have hn := near_of_ordered l.renorm l.contact l.many l.mass
  let O' := install O (fun _ => L) (fun _ => hd)
  obtain ⟨G,sw,sm,p⟩ := LatticeDag.functions ch g k
  have v : LatticeOpen.Words P O Y G := ⟨sw,sm⟩
  have sp := unchanged v (r G v) d
  have f := p sp
  obtain ⟨t,hc,nn,hs⟩ := LatticeDag.limits ch c g k sw sp f
  have th : LatticeOpen.Theories P O' names Y G t := ⟨⟨sw,sm⟩,hc,nn,hs⟩
  exact ⟨G,t,th,f,lift_nodes f c (fixed_exact h hn a O') th⟩

#print axioms DerivativeFields.Retains
#print axioms DerivativeFields.retention_iff
#print axioms DerivativeFields.fixed_exact
#print axioms DerivativeFields.fixed_nodes

end DerivativeFields
end
