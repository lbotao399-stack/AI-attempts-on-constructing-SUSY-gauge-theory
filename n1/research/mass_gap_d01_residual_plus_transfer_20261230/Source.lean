import MassLift.Front
import LatticeDag.Prescriptions

/-! Use the null family in CarriesPlus in the second of two slots. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory} {P : Programme} {X : Auxiliary P}
open LatticeGap.Xi (IterLim)
open LatticeDag.OneMap (Fam fam plusFam CarriesPlus)

def source (X : Auxiliary P) (i N : ℕ) (j : Probe) : ℂ :=
  expect (P.tr.β i N) (P.tr.m i N) fun U =>
    P.R.field i N j.W j.f U * plusA X i N j.g U

theorem back_goal (i N : ℕ) (V : Third)
    (hv : leading P.R i N V = goal X i N) (j : Probe) :
    back P.R i N j V.val = source X i N j := by
  rw [back_apply, Renormalization.corr, source]
  apply expect_eq
  intro U
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [← mul_sub, ← targetA X i N j.g]
  exact Exchange.null_mul_left (leading_read P.R i N V (target_mem X i N) hv j.g U) _

def second (tr : Trajectory) (i N : ℕ) (F : Fam) (j : Probe) : Fam →ₗ[ℂ] ℂ where
  toFun H := OneMap.corr tr i N (Function.update ![F, 0] 1 H) ![j.f, j.g]
  map_add' := OneMap.corr_add i N ![F, 0] ![j.f, j.g] 1
  map_smul' := OneMap.corr_smul i N ![F, 0] ![j.f, j.g] 1

theorem second_apply (i N : ℕ) (F H : Fam) (j : Probe) :
    second tr i N F j H = OneMap.corr tr i N ![F, H] ![j.f, j.g] := by
  have e : Function.update ![F, 0] 1 H = ![F, H] := by
    funext a
    fin_cases a <;> simp
  exact congrArg (fun v => OneMap.corr tr i N v ![j.f, j.g]) e

theorem source_difference (X : Auxiliary P) (i N : ℕ) (j : Probe) (V : Label) :
    OneMap.corr P.tr i N ![fam P.R j.W, fam P.R V - plusFam X.Z] ![j.f, j.g] =
      back P.R i N j V - source X i N j := by
  rw [← second_apply, map_sub, second_apply, second_apply, back_apply]
  have e : ![fam P.R j.W, fam P.R V] = fun a => fam P.R (![j.W, V] a) := by
    funext a
    fin_cases a <;> rfl
  rw [e, OneMap.corr_fam]
  congr 1
  simp only [OneMap.corr, source, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_succ,
    OneMap.field_plusFam X]
  rfl

/-- One fixed direction for all periods, cutoffs, probes and selections. -/
theorem source_direction (h : CarriesPlus X) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ j : Probe, IterLim (fun i N =>
      back P.R i N j ((c • plusName).val) - source X i N j) 0 := by
  obtain ⟨𝓕, m, c, hc, V, hv, hd⟩ := h
  have e : V = (c • plusName).val := Subtype.ext hv
  refine ⟨c, hc, fun j => ?_⟩
  have key := hd.2 2 ![fam P.R j.W, fam P.R V - plusFam X.Z] ![j.f, j.g] 1
    (fun a => by
      fin_cases a
      · exact m j.W
      · exact hd.1)
    (OneMap.separated_of_timeOrdered j.ordered) rfl
  simp only [source_difference, e] at key
  exact key

theorem source_limit (s : Selection P.R) {V : Label} {j : Probe}
    (h : IterLim (fun i N => back P.R i N j V - source X i N j) 0) :
    Tendsto (fun p : ℕ × ℕ => source X (s.p p.1) (s.c p.2) j) stages
      (𝓝 (measurement s j V)) := by
  have ht := staged_limit (h.sub s.hp s.hc)
  simpa only [sub_sub_cancel, sub_zero] using (tested s j V).sub ht

#print axioms MassLift.source
#print axioms MassLift.back_goal
#print axioms MassLift.second
#print axioms MassLift.second_apply
#print axioms MassLift.source_difference
#print axioms MassLift.source_direction
#print axioms MassLift.source_limit

end MassLift
end
