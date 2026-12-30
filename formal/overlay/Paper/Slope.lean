import Paper.Average

/-! # Derivatives along a path in the Grassmann algebra -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Module
noncomputable section

/-- The path `f` has the derivative `f'` at zero, tested with every linear functional. -/
def Slope {V : Type*} [AddCommGroup V] [Module ℂ V] (f : ℝ → V) (f' : V) : Prop :=
  ∀ φ : V →ₗ[ℂ] ℂ, HasDerivAt (fun t => φ (f t)) (φ f') 0
section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {f g : ℝ → V} {f' g' : V}
lemma slope_const (v : V) : Slope (fun _ => v) 0 := fun φ => by simpa using hasDerivAt_const (0:ℝ) (φ v)
lemma Slope.map (h : Slope f f') (L : V →ₗ[ℂ] W) : Slope (fun t => L (f t)) (L f') := fun φ => h (φ ∘ₗ L)
lemma Slope.add (hf : Slope f f') (hg : Slope g g') : Slope (fun t => f t+g t) (f'+g') := fun φ => by
  simpa only [map_add] using (hf φ).fun_add (hg φ)
lemma Slope.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → V} {f' : ι → V} (h : ∀ i, Slope (f i) (f' i)) :
    Slope (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) := fun φ => by
  simpa only [map_sum] using HasDerivAt.fun_sum fun i _ => h i φ
lemma Slope.smul {c : ℝ → ℂ} {c' : ℂ} (hc : HasDerivAt c c' 0) (h : Slope f f') : Slope (fun t => c t • f t) (c' • f 0+c 0 • f') := fun φ => by
  simpa only [map_add,map_smul,smul_eq_mul] using hc.fun_mul (h φ)
lemma Slope.congr (h : Slope f f') (e : f=ᶠ[nhds 0] g) : Slope g f' := fun φ =>
  (h φ).congr_of_eventuallyEq (e.mono fun t ht => by simp only [ht])
lemma Slope.eq (h : Slope f f') (e : f'=g') : Slope f g' := e ▸ h
/-- The product rule for a family of linear maps. -/
lemma Slope.apply [Module.Finite ℂ V] (hf : Slope f f') {L : ℝ → V →ₗ[ℂ] W} {L' : V →ₗ[ℂ] W} (hL : ∀ v, Slope (fun t => L t v) (L' v)) :
    Slope (fun t => L t (f t)) (L' (f 0)+L 0 f') := by
  have e : (fun t => L t (f t))=fun t => ∑ i, (finBasis ℂ V).coord i (f t) • L t (finBasis ℂ V i) := by
    funext t; exact Tame.expand (X:=ℝ) f (L t) t
  rw [e]
  refine (Slope.sum _ fun i => (hL (finBasis ℂ V i)).smul (hf ((finBasis ℂ V).coord i))).eq ?_
  rw [Finset.sum_add_distrib,add_comm,Tame.expand (X:=ℝ) f L' 0,Tame.expand (X:=ℝ) (fun _ => f') (L 0) 0]
end
variable {n : Type*} [Fintype n] [DecidableEq n]
lemma Slope.mul {f g : ℝ → Grass n} {f' g' : Grass n} (hf : Slope f f') (hg : Slope g g') :
    Slope (fun t => f t*g t) (f'*g 0+f 0*g') :=
  hg.apply (L:=fun t => LinearMap.mulLeft ℂ (f t)) (L':=LinearMap.mulLeft ℂ f') fun v => hf.map (LinearMap.mulRight ℂ v)
lemma Slope.pow {f : ℝ → Grass n} {f' : Grass n} (h : Slope f f') (z : f 0=0) : ∀ k : ℕ, Slope (fun t => f t^k) (if k=1 then f' else 0)
  | 0 => by simpa using slope_const (1:Grass n)
  | k+1 => by
    have := (h.pow z k).mul h
    simp only [← pow_succ] at this
    refine this.eq ?_
    rw [z,mul_zero,zero_add]
    rcases k with _|k
    · simp
    · simp
lemma slope_form {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} (h : ∀ p q, HasDerivAt (fun t => M t p q) (M' p q) 0) :
    Slope (fun t => (form (M t) : Grass n)) (form M' : Grass n) := by
  unfold form
  refine (Slope.sum (V:=Grass n) Finset.univ (f:=fun p t => ∑ q, M t p q • (gen p*gen q)) (f':=fun p => ∑ q, M' p q • (gen p*gen q)) fun p => Slope.sum Finset.univ fun q => ?_).map ((1/2:ℂ) • LinearMap.id)
  have := (slope_const (gen p*gen q : Grass n)).smul (h p q)
  exact this.eq (by simp)
/-- The derivative of a Gaussian element. -/
theorem slope_gaussian {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} (h : ∀ p q, HasDerivAt (fun t => M t p q) (M' p q) 0) :
    Slope (fun t => gaussianOn (M t)) (gaussianOn (M 0)*form M') := by
  have e : ∀ t, gaussianOn (M t)=gaussianOn (M 0)*gaussianOn (M t-M 0) := fun t => by
    have k := exp_add (form_even (M 0)) (form_even (M t-M 0)) (form_body _) (form_body _)
    rw [← form_add,add_sub_cancel] at k; exact k
  have d : Slope (fun t => form (M t-M 0)) (form M') := slope_form fun p q => by
    simpa using (h p q).sub_const (M 0 p q)
  have z : (form (M 0-M 0) : Grass n)=0 := by unfold form; simp
  have s : Slope (fun t => gaussianOn (M t-M 0)) (form M') := by
    unfold gaussianOn
    refine (Slope.sum (Finset.range (Fintype.card n+1)) fun k => (d.pow z k).map (((k.factorial:ℂ)⁻¹) • LinearMap.id)).eq ?_
    rcases isEmpty_or_nonempty n with he | he
    · have : (form M' : Grass n)=0 := by unfold form; simp
      simp [this]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk; simp [hk]
    · intro k; exact absurd (Finset.mem_range.mpr (by have := Fintype.card_pos (α:=n); omega)) k
  exact (s.map (LinearMap.mulLeft ℂ (gaussianOn (M 0)))).congr (Filter.Eventually.of_forall fun t => (e t).symm)
end
end Paper
