import TargetReconstruction.Bounds.Nodes
import TargetReconstruction.Periodic.WordNSpin

/-! # Polynomial maps on the two spin factors -/

namespace TargetReconstruction.Bounds.Enlarge
open Paper Periodic.WordN MvPolynomial
open scoped ComplexConjugate
noncomputable section

abbrev G := SL2 × SL2
abbrev Index := Bool × Fin 2 × Fin 2
abbrev Poly := MvPolynomial Index ℂ

def entry (g : G) (i : Index) : ℂ :=
  if i.1 then g.1.val i.2.1 i.2.2 else g.2.val i.2.1 i.2.2

lemma entry_mul (g h : G) (i : Index) :
    entry (g*h) i = ∑ k, entry g (i.1, i.2.1, k) * entry h (i.1, k, i.2.2) := by
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [entry, Matrix.mul_apply]

lemma entry_inj : Function.Injective entry := by
  intro g h e
  apply Prod.ext <;> apply Matrix.SpecialLinearGroup.ext <;> intro i j
  · exact congrFun e (true,i,j)
  · exact congrFun e (false,i,j)

def flipBar : G →* G where
  toFun g := (bar g.2, bar g.1)
  map_one' := Prod.ext (map_one bar) (map_one bar)
  map_mul' _ _ := Prod.ext (map_mul bar _ _) (map_mul bar _ _)

lemma flip_twice (g : G) : flipBar (flipBar g) = g :=
  Prod.ext (bar_bar _) (bar_bar _)

lemma translate_poly (p : Poly) (h : G) :
    ∃ q : Poly, ∀ g, eval (entry (g*h)) p = eval (entry g) q := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, fun g => by simp⟩
  | add p q hp hq =>
    obtain ⟨p',ep⟩ := hp
    obtain ⟨q',eq⟩ := hq
    exact ⟨p'+q', fun g => by rw [map_add, map_add, ep, eq]⟩
  | mul_X p i hp =>
    obtain ⟨p',ep⟩ := hp
    refine ⟨p' * ∑ k, X (i.1,i.2.1,k) * C (entry h (i.1,k,i.2.2)), fun g => ?_⟩
    simp only [map_mul, map_sum, eval_C, eval_X, ep, entry_mul g h]

lemma flip_poly (p : Poly) :
    ∃ q : Poly, ∀ g, conj (eval (entry (flipBar g)) p) = eval (entry g) q := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C (conj a), fun g => by simp⟩
  | add p q hp hq =>
    obtain ⟨p',ep⟩ := hp
    obtain ⟨q',eq⟩ := hq
    exact ⟨p'+q', fun g => by simp only [map_add, ep, eq]⟩
  | mul_X p i hp =>
    obtain ⟨p',ep⟩ := hp
    refine ⟨p' * X (!i.1,i.2), fun g => ?_⟩
    simp only [map_mul, eval_X, ep]
    rcases i with ⟨b,i,j⟩
    cases b <;> simp [entry, flipBar, bar_val]

variable {R : Type} [AddCommGroup R] [Module ℂ R]

/-- Expand the orbit in polynomials, allowing arbitrary functions as coefficients. -/
def Regular (f : G → R) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → Poly) (u : ι → G → R),
    ∀ x g, f (x*g) = ∑ i, eval (entry g) (p i) • u i x

lemma regular_const (r : R) : Regular (fun _ => r) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ _ => r, by simp⟩

lemma Regular.add {f f' : G → R} (h : Regular f) (h' : Regular f') : Regular (f + f') := by
  obtain ⟨ι,_,p,u,e⟩ := h
  obtain ⟨κ,_,q,v,d⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim p q, Sum.elim u v, fun x g => ?_⟩
  simp only [Pi.add_apply, e, d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

lemma Regular.smul {f : G → R} (h : Regular f) (c : ℂ) : Regular (c • f) := by
  obtain ⟨ι,_,p,u,e⟩ := h
  refine ⟨ι, inferInstance, p, fun i x => c • u i x, fun x g => ?_⟩
  simp only [Pi.smul_apply, e, Finset.smul_sum, smul_comm c]

lemma Regular.translate {f : G → R} (h : Regular f) (a : G) :
    Regular (fun g => f (g*a)) := by
  obtain ⟨ι,_,p,u,e⟩ := h
  choose q hq using fun i => translate_poly (p i) a
  exact ⟨ι, inferInstance, q, u, fun x g => by simp only [mul_assoc, e x (g*a), hq]⟩

lemma Regular.reflect {f : G → R} (h : Regular f) (θ : R →ₛₗ[starRingEnd ℂ] R) :
    Regular (fun g => θ (f (flipBar g))) := by
  obtain ⟨ι,_,p,u,e⟩ := h
  choose q hq using fun i => flip_poly (p i)
  refine ⟨ι, inferInstance, q, fun i x => θ (u i (flipBar x)), fun x g => ?_⟩
  simp only [map_mul, e, map_sum, map_smulₛₗ, hq]

lemma regular_eval (p : Poly) (a : G) (r : R) :
    Regular (fun g => eval (entry (a*g)) p • r) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using regular_const (c • r)
  | add p q hp hq =>
    simp only [map_add, add_smul]
    exact hp.add hq
  | mul_X p j hp =>
    obtain ⟨ι,_,q,u,e⟩ := hp
    refine ⟨ι × Fin 2, inferInstance, fun (i,k) => X (j.1,k,j.2.2) * q i,
      fun (i,k) x => entry (a*x) (j.1,j.2.1,k) • u i x, fun x g => ?_⟩
    dsimp only at e ⊢
    rw [map_mul, eval_X, mul_comm, mul_smul, e, ← mul_assoc, entry_mul,
      Finset.smul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, eval_X, smul_smul, smul_smul]
    congr 1
    ring

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
variable (X : RawArray p N Z)

lemma linear_turn (a : G) (ha : RightAngle a.1 a.2) (c : ℂ) (r : X.R) :
    X.turn a • (c • r) = c • X.turn a • r := by
  rw [X.semilinear, X.turn_linear _ _ ha]
  rfl

def theta : X.R →ₛₗ[starRingEnd ℂ] X.R where
  toFun r := X.θ • r
  map_add' _ _ := smul_add _ _ _
  map_smul' c r := by rw [X.semilinear, X.θ_conj]

/-- Equivariant polynomial functions. -/
def labels : Submodule ℂ (G → X.R) where
  carrier := {f | Regular f ∧ ∀ a : G, RightAngle a.1 a.2 → ∀ x, f (a*x) = X.turn a • f x}
  zero_mem' := ⟨regular_const 0, fun _ _ _ => (smul_zero _).symm⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    exact ⟨hf.add hg, fun a ha x => by simp only [Pi.add_apply, h a ha, k a ha, smul_add]⟩
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    exact ⟨hf.smul c, fun a ha x => by simp only [Pi.smul_apply, h a ha, linear_turn X a ha]⟩

def reflect : labels X →ₛₗ[starRingEnd ℂ] labels X where
  toFun f := ⟨fun x => theta X (f.val (flipBar x)), f.property.1.reflect (theta X), by
    intro a ha x
    have h : RightAngle (flipBar a).1 (flipBar a).2 := ha.swap rfl rfl
    have t : X.θ * X.turn (flipBar a) = X.turn a * X.θ := by
      have e := X.θ_turn _ _ (flipBar (flipBar a)).1 (flipBar (flipBar a)).2 h rfl rfl
      rw [flip_twice] at e
      exact e
    dsimp only
    rw [map_mul, f.property.2 _ h]
    change X.θ • X.turn (flipBar a) • f.val (flipBar x) = X.turn a • X.θ • f.val (flipBar x)
    rw [smul_smul, t, smul_smul]⟩
  map_add' f g := Subtype.ext (funext fun x => map_add (theta X) _ _)
  map_smul' c f := Subtype.ext (funext fun x => map_smulₛₗ (theta X) c _)

def translate : G →* Module.End ℂ (labels X) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.val (x*g), f.property.1.translate g, fun a ha x => by
        dsimp only
        rw [mul_assoc, f.property.2 a ha]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g h).symm)

/-- Project the coefficients into the label space, fixing every translate. -/
lemma expansion (f : labels X) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Poly) (v : ι → labels X),
      ∀ g, translate X g f = ∑ i, eval (entry g) (q i) • v i := by
  obtain ⟨ι,_,q,u,e⟩ := f.property.1
  obtain ⟨L,hL⟩ := (LinearMap.id : labels X →ₗ[ℂ] labels X).exists_extend
  refine ⟨ι, inferInstance, q, fun i => L (u i), fun g => ?_⟩
  have d : (translate X g f).val = ∑ i, eval (entry g) (q i) • u i := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact e x g
  have hd : L (translate X g f).val = translate X g f := DFunLike.congr_fun hL (translate X g f)
  rw [d, map_sum] at hd
  simpa only [map_smul] using hd.symm

lemma local_finite (f : labels X) :
    ∃ W : Submodule ℂ (labels X), FiniteDimensional ℂ W ∧ f ∈ W ∧
      ∀ g, ∀ w ∈ W, translate X g w ∈ W := by
  obtain ⟨ι,_,q,v,hv⟩ := expansion X f
  let W := Submodule.span ℂ (Set.range fun g => translate X g f)
  have mem (g : G) : translate X g f ∈ W := Submodule.subset_span ⟨g,rfl⟩
  refine ⟨W, ?_, by simpa using mem 1, fun g => ?_⟩
  · have h : W ≤ Submodule.span ℂ (Set.range v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      change translate X g f ∈ Submodule.span ℂ (Set.range v)
      rw [hv]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    haveI := Module.Finite.span_of_finite ℂ (Set.finite_range v)
    exact FiniteDimensional.of_injective (V₂ := ↥(Submodule.span ℂ (Set.range v)))
      (Submodule.inclusion h) (Submodule.inclusion_injective h)
  · suffices W ≤ W.comap (translate X g) from fun _ hw => this hw
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have h := mem (g*a)
    rw [map_mul] at h
    exact h

def ops : Ops (labels X) where
  star := reflect X
  rot := translate X
  finite := local_finite X
  polynomial f r := by
    obtain ⟨ι,_,q,v,hv⟩ := expansion X f
    refine ⟨∑ i, q i * C (r (v i)), fun A B => ?_⟩
    rw [hv, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, map_mul, eval_C]
    rfl

end
end TargetReconstruction.Bounds.Enlarge
