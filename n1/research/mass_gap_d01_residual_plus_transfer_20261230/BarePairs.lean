import MassLift.Readings

/-! Test the actual centered insertion against a single earlier label. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IterLim)
open LatticeDag.OneMap (Fam fam plusFam CarriesPlus)
variable {s : Selection P.R} {E : FieldNodes.Euclid P}

def source0 (X : Auxiliary P) (i N : ℕ) (j : Probe) : ℂ :=
  expect (P.tr.β i N) 0 fun U =>
    field0 X i N j.W j.f U * plus0 X i N j.g U

theorem singlet_even (α β : Fin 4) : singletRaw α β ∈ Exchange.RawPar 0 := by
  refine Submodule.sum_mem _ fun a _ =>
    Submodule.subset_span ⟨[(.gluino [] α,a),(.gluino [] β,a)],?_,rfl⟩
  simp [List.countP_cons, Exchange.isGluino]
  decide

theorem source_even (X : Auxiliary P) (i N : ℕ) (f : Test)
    (U : Config (P.tr.size i N)) :
    plusSmear X i N f U ∈ Exchange.Par (P.tr.size i N) 0 := by
  have h : plusRaw ∈ Exchange.RawPar 0 := by
    rw [plus_expression]
    exact Submodule.smul_mem _ _ (sub_mem (singlet_even 1 0) (singlet_even 0 1))
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Exchange.polyAt_par h _ _ x)))

theorem swapA (X : Auxiliary P) (i N : ℕ) (j : Probe) :
    insertA X j.g [(j.W,j.f)] i N = source X i N j := by
  apply expect_eq
  intro U
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact Exchange.even_comm (sub_mem (source_even X i N j.g U) (Exchange.Par.scalar _)) _

theorem swap0 (X : Auxiliary P) (i N : ℕ) (j : Probe) :
    insert0 X j.g [(j.W,j.f)] i N = source0 X i N j := by
  apply expect_eq
  intro U
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact Exchange.even_comm (sub_mem (source_even X i N j.g U) (Exchange.Par.scalar _)) _

theorem probe_sep (j : Probe) : SepA [j.f,j.g] := by
  have h := OneMap.separated_of_timeOrdered j.ordered
  have a := h.1 0
  have b := h.1 1
  have c := h.2 0 1 (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a b c
  simp [SepA,a,b,c]

theorem probe_reverse (j : Probe) : SepA [j.g,j.f] := by
  have h := probe_sep j
  simpa [SepA, and_comm, disjoint_comm] using h

theorem back_pair (R : Renormalization tr) (i N : ℕ) (j : Probe) (V : Label) :
    back R i N j V = corrA R i N [(j.W,j.f),(V,j.g)] := by
  rw [back_apply, ← LatticeDag.Xi.corrA_ofFn]
  simp [List.ofFn_succ]

theorem zero_back (i N : ℕ) (j : Probe) (V : Third)
    (hv : leading (atZero X) i N V = goal X i N) :
    back (atZero X) i N j V.val = source0 X i N j := by
  rw [back_pair]
  apply expect_eq
  intro U
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have eq := Exchange.null_mul_left
    (leading_read (atZero X) i N V (target_mem X i N) hv j.g U)
    (field0 X i N j.W j.f U)
  rw [target0, mul_sub] at eq
  exact eq

#print axioms MassLift.source0
#print axioms MassLift.singlet_even
#print axioms MassLift.source_even
#print axioms MassLift.swapA
#print axioms MassLift.swap0
#print axioms MassLift.probe_sep
#print axioms MassLift.probe_reverse
#print axioms MassLift.back_pair
#print axioms MassLift.zero_back

end MassLift
end
