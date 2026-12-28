import XuGap.HarmonicTurn

/-!
# Recover a finite mode vector by sampling finitely many directions

The sample points are chosen from the span of the evaluation vectors.
There is no independence assumption on the polynomial coordinates.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)

structure ModeSamples (A : AngleModes ρ G E) where
  n : ℕ
  point : Fin n → UnitSphere₃
  decode : (Fin n → ℂ) →ₗ[ℂ] E
  exactValue : ∀ f, decode (fun i => A.val f (point i)) = f

theorem AngleModes.val_ext {f g : E} (h : ∀ ω, A.val f ω = A.val g ω) : f = g := by
  have a := A.direction f
  rw [show A.val f = A.val g from ContinuousMap.ext h,A.direction] at a
  exact (congrArg Prod.snd a).symm

def AngleModes.readSample {n : ℕ} (x : Fin n → UnitSphere₃) : E →ₗ[ℂ] Fin n → ℂ where
  toFun f i := A.val f (x i)
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

theorem AngleModes.has_samples : Nonempty (ModeSamples A) := by
  obtain ⟨v,hv,hspan,-⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range A.eval)
  choose x hx using hv
  have inj : LinearMap.ker (A.readSample x) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun f hf => ?_
    apply A.val_ext
    intro ω
    simp only [map_zero,ContinuousMap.zero_apply,← A.dual]
    have hm : A.eval ω ∈ Submodule.span ℂ (range v) :=
      hspan.symm ▸ Submodule.subset_span (mem_range_self ω)
    generalize A.eval ω = y at hm ⊢
    induction hm using Submodule.span_induction with
    | mem k hk =>
      obtain ⟨i,rfl⟩ := hk
      rw [← hx i,A.dual]
      exact congrFun hf i
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
    | smul c a _ ha => rw [inner_smul_left,ha,mul_zero]
  obtain ⟨d,hd⟩ := (A.readSample x).exists_leftInverse_of_injective inj
  exact ⟨⟨_,x,d,fun f => LinearMap.congr_fun hd f⟩⟩

#print axioms XuGap.AngleModes.val_ext
#print axioms XuGap.AngleModes.has_samples

end XuGap
