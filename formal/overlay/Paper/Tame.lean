import Paper.Grassmann
import Paper.Pushdown

/-! # Bounded measurable functions with values in a Grassmann algebra -/
namespace Paper
open Matrix MeasureTheory Module
noncomputable section
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

instance grass_finite : Module.Finite ℂ (Grass n) := by
  letI : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  have z : ∀ i, Fintype.card n < i → (⋀[ℂ]^i (n → ℂ)) = ⊥ := by
    intro i hi
    have : IsEmpty (Set.powersetCard n i) := ⟨fun s => by
      have := Finset.card_le_univ s.1
      have h : s.1.card = i := s.2
      omega⟩
    have : Subsingleton (⋀[ℂ]^i (n → ℂ)) := ((Pi.basisFun ℂ n).exteriorPower i).repr.toEquiv.subsingleton
    exact Submodule.eq_bot_of_subsingleton
  have t : (⨆ i, ⋀[ℂ]^i (n → ℂ)) = (⊤ : Submodule ℂ (Grass n)) :=
    (DirectSum.Decomposition.isInternal (fun i : ℕ => ⋀[ℂ]^i (n → ℂ))).submodule_iSup_eq_top
  have s : (⨆ i, ⋀[ℂ]^i (n → ℂ)) = (Finset.range (Fintype.card n+1)).sup fun i => ⋀[ℂ]^i (n → ℂ) := by
    refine le_antisymm (iSup_le fun i => ?_) (Finset.sup_le fun i _ => le_iSup (fun i => ⋀[ℂ]^i (n → ℂ)) i)
    rcases lt_or_ge (Fintype.card n) i with h | h
    · rw [z i h]; exact bot_le
    · exact Finset.le_sup (f:=fun i => ⋀[ℂ]^i (n → ℂ)) (Finset.mem_range.mpr (by omega))
  have f : Module.Finite ℂ ((Finset.range (Fintype.card n+1)).sup fun i => ⋀[ℂ]^i (n → ℂ) : Submodule ℂ (Grass n)) := by
    refine Submodule.finite_finset_sup _ _
  rw [← s,t] at f
  exact Module.Finite.equiv Submodule.topEquiv

/-- All linear functionals of `f` are measurable and bounded. -/
def Tame {X V : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℂ V] (f : X → V) : Prop :=
  ∀ φ : V →ₗ[ℂ] ℂ, Measurable (fun x => φ (f x)) ∧ ∃ C, ∀ x, ‖φ (f x)‖ ≤ C
variable {X : Type*} [MeasurableSpace X]
section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
lemma tame_const (v : V) : Tame fun _ : X => v := fun φ => ⟨measurable_const,‖φ v‖,fun _ => le_rfl⟩
lemma Tame.map {f : X → V} (h : Tame f) (L : V →ₗ[ℂ] W) : Tame fun x => L (f x) := fun φ => h (φ ∘ₗ L)
lemma Tame.add {f g : X → V} (hf : Tame f) (hg : Tame g) : Tame fun x => f x+g x := fun φ => by
  obtain ⟨a,A,hA⟩ := hf φ; obtain ⟨b,B,hB⟩ := hg φ
  simp only [map_add]
  exact ⟨a.add b,A+B,fun x => (norm_add_le _ _).trans (add_le_add (hA x) (hB x))⟩
lemma Tame.sum {ι : Type*} (s : Finset ι) {f : ι → X → V} (h : ∀ i, Tame (f i)) : Tame fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tame_const (X:=X) (0:V)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
lemma Tame.smul {c : X → ℂ} (mc : Measurable c) (bc : ∃ C, ∀ x, ‖c x‖ ≤ C) {f : X → V} (h : Tame f) : Tame fun x => c x • f x := fun φ => by
  obtain ⟨a,A,hA⟩ := h φ; obtain ⟨C,hC⟩ := bc
  simp only [map_smul,smul_eq_mul]
  exact ⟨mc.mul a,C*A,fun x => (norm_mul_le _ _).trans (mul_le_mul (hC x) (hA x) (norm_nonneg _) ((norm_nonneg _).trans (hC x)))⟩
lemma Tame.expand [Module.Finite ℂ V] (f : X → V) (φ : V →ₗ[ℂ] W) (x : X) :
    φ (f x) = ∑ i, (finBasis ℂ V).coord i (f x) • φ (finBasis ℂ V i) := by
  conv_lhs => rw [← (finBasis ℂ V).sum_repr (f x)]
  rw [map_sum]; simp only [map_smul]; rfl
/-- A bounded measurable family of linear maps, applied to a bounded measurable function. -/
lemma Tame.apply [Module.Finite ℂ V] {f : X → V} (hf : Tame f) {L : X → V →ₗ[ℂ] W} (hL : ∀ v, Tame fun x => L x v) :
    Tame fun x => L x (f x) := by
  have e : (fun x => L x (f x)) = fun x => ∑ i, (finBasis ℂ V).coord i (f x) • L x (finBasis ℂ V i) := by
    funext x; exact Tame.expand f (L x) x
  rw [e]
  exact Tame.sum _ fun i => Tame.smul (hf _).1 (hf _).2 (hL _)
end
lemma Tame.mul {f g : X → Grass n} (hf : Tame f) (hg : Tame g) : Tame fun x => f x*g x :=
  hg.apply (L:=fun x => LinearMap.mulLeft ℂ (f x)) fun v => hf.map (LinearMap.mulRight ℂ v)
/-- A substitution with bounded measurable coefficients preserves the class. -/
lemma tame_subst {R : X → Matrix n m ℂ} (mR : ∀ p q, Measurable fun x => R x p q) (bR : ∀ p q, ∃ C, ∀ x, ‖R x p q‖ ≤ C) (A : Grass n) :
    Tame fun x => subst (R x) A := by
  induction A using ExteriorAlgebra.induction with
  | algebraMap r => simpa only [AlgHom.commutes] using tame_const (X:=X) _
  | ι v =>
    have e : ExteriorAlgebra.ι ℂ v = ∑ p, v p • gen p := by
      conv_lhs => rw [show v = ∑ p, v p • Pi.single p (1:ℂ) by rw [← pi_eq_sum_univ']]
      rw [map_sum]; simp only [map_smul]; rfl
    rw [e]; simp only [map_sum,map_smul,subst_gen]
    exact Tame.sum _ fun p => (Tame.sum _ fun q => Tame.smul (mR p q) (bR p q) (tame_const (gen q))).map (v p • LinearMap.id)
  | mul a b ha hb => simpa only [map_mul] using ha.mul hb
  | add a b ha hb => simpa only [map_add] using ha.add hb
end
end Paper
