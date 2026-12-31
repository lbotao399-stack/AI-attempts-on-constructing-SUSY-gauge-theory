import TargetReconstruction.Turn.Nodes
import TargetReconstruction.TargetCutoffs.Algebra
import TargetReconstruction.TargetCutoffs.Smeared

/-! # A quarter turn from vanishing defects -/

namespace TargetReconstruction
open Filter Paper
open scoped Topology
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}

section
variable {N : ℕ+}

private def fields (F : SiteFields o N) (d : ℝ) (w : Word V) : Observables N :=
  (w.map fun e => F.observable d e.1 e.2).prod

private lemma fields_apply (F : SiteFields o N) (d : ℝ) (w : Word V) (U : GaugeField (N*2)) :
    (fields F d w).1 U = (w.map fun e => F.smeared d e.1 e.2 U).prod := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change F.smeared d e.1 e.2 U * (fields F d w).1 U = _
    rw [ih, List.map_cons, List.prod_cons]

/-- The prefix has turned labels, and the suffix has turned fields. -/
private def mixed (h2 : QuarterTame) (F : SiteFields o N) (d : ℝ) (i j : Fin 4) (t w : Word V) : Observables N :=
  fields F d t * ⟨quarterObservable i j (fields F d w).1, h2 N i j _ (fields F d w).2⟩

private lemma mixed_apply (h2 : QuarterTame) (F : SiteFields o N) (d : ℝ) (i j : Fin 4) (t w : Word V) (U : GaugeField (N*2)) :
    (mixed h2 F d i j t w).1 U = (t.map fun e => F.smeared d e.1 e.2 U).prod *
      quarterGluino i j (w.map fun e => F.smeared d e.1 e.2 (quarterLinks i j U)).prod := by
  change (fields F d t).1 U * quarterGluino i j ((fields F d w).1 (quarterLinks i j U)) = _
  rw [fields_apply, fields_apply]

private lemma mixed_sub (h2 : QuarterTame) (F : SiteFields o N) (d β : ℝ) (c : SU2 → ℝ)
    (E : Observables N →ₗ[ℂ] ℂ) (hE : ∀ X, E X = expectation β c X.1)
    (i j : Fin 4) (A B : SL2) (t w : Word V) (v : V) (f g : Test) :
    E (mixed h2 F d i j (t ++ [(o.rot (A,B) v,g)]) w) - E (mixed h2 F d i j t ((v,f) :: w)) =
      expectation β c fun U => (t.map fun e => F.smeared d e.1 e.2 U).prod * F.turnDefect d i j A B v f g U *
        quarterGluino i j (w.map fun e => F.smeared d e.1 e.2 (quarterLinks i j U)).prod := by
  rw [← map_sub, hE]
  congr 1
  funext U
  rw [Subalgebra.coe_sub, Pi.sub_apply, mixed_apply, mixed_apply]
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
    mul_one, map_mul, SiteFields.turnDefect, mul_sub, sub_mul, mul_assoc]

end

private lemma snoc_pair {α : Type} {R : α → α → Prop} {u t : List α} {a b : α}
    (h : List.Forall₂ R u t) (hab : R a b) : List.Forall₂ R (u ++ [a]) (t ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons he _ ih => exact .cons he ih

private lemma telescope (h2 : QuarterTame) {d : ℝ} {c : SU2 → ℝ} {β : ℕ → ℝ} {N : ℕ → ℕ+}
    (F : ∀ n, SiteFields o (N n)) (E : ∀ n, Observables (N n) →ₗ[ℂ] ℂ)
    (hE : ∀ n X, E n X = expectation (β n) c X.1) (hF : DefectsVanish o d c β N F)
    {i j : Fin 4} (ne : i ≠ j) {A B : SL2} (q : QuarterLift i j A B)
    {w w' : Word V} (hw : Turned o A B w w') (u t : Word V) (ht : Turned o A B u t) (hs : Separate d (u ++ w)) :
    Tendsto (fun n => (F n).value d (β n) c (t ++ w') - E n (mixed h2 (F n) d i j t w)) atTop (𝓝 0) := by
  unfold Turned at hw
  induction hw generalizing u t with
  | nil =>
    have heq (n : ℕ) : (F n).value d (β n) c (t ++ []) = E n (mixed h2 (F n) d i j t []) := by
      rw [List.append_nil, SiteFields.value_eq _ _ _ _ _ (hE n)]
      apply congrArg (E n)
      apply Subtype.ext
      funext U
      change (fields (F n) d t).1 U = _
      simp only [mixed_apply, fields_apply, List.map_nil, List.prod_nil, map_one, mul_one]
    simp only [heq, sub_self]
    exact tendsto_const_nhds
  | @cons a b w w' hab _ ih =>
    obtain ⟨v,f⟩ := a
    obtain ⟨z,g⟩ := b
    change z = o.rot (A,B) v ∧ _ at hab
    have hz := hab.1
    subst z
    have hr := ih (u ++ [(v,f)]) (t ++ [(o.rot (A,B) v,g)]) (snoc_pair ht hab)
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hs)
    have hl := hF i j ne A B q u w t v f g hs ht hab.2
    simp only [← mixed_sub h2 (F _) d _ c _ (hE _) i j A B t w v f g] at hl
    simpa only [List.append_assoc, List.cons_append, List.nil_append, sub_add_sub_cancel, zero_add] using hr.add hl

theorem quarterStep_of (h1 : TurnExpectation) (h2 : QuarterTame) (h3 : QuarterSeparate) : QuarterStep := by
  intro V _ _ o d c β N F S _ hc hS hF i j ne A B q w w' hs hw
  choose E hE _ using fun n => linearExpectation (N n) (β n) c hc
  have hlim := telescope h2 F E hE hF ne q hw [] [] List.Forall₂.nil hs
  have heq (n : ℕ) : E n (mixed h2 (F n) d i j [] w) = (F n).value d (β n) c w := by
    rw [SiteFields.value, ← h1 (N n) (β n) c hc i j ne, hE]
    congr 1
    funext U
    simp only [mixed_apply, List.map_nil, List.prod_nil, one_mul]
  simp only [List.nil_append, heq] at hlim
  have hs' := h3 V o d i j ne A B q w w' hs hw
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hS w' hs').sub (hS w hs)) hlim)

end
end TargetReconstruction
