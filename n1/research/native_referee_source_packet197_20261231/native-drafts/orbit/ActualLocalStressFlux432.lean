import ActualSelectedAngularGeneration432

/-! Actual local stress-contact provider. Only original symmetry
and conservation are used in the off-diagonal divergence argument.
The literal compact separated momentum/rotation source identities
are converted to small-box flux without assuming global rotations. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Paper Matrix Complex MeasureTheory Filter Flux.Bump Rotation.Boxes
open scoped Topology ContDiff BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {o : Ops V} {G : Points V}
variable {T : Fin 4 → Fin 4 → V} {k : ℕ}

/-- Purely local already supplied stress symmetry and conservation.
No momentum/spin contact assumption and no full rotation. -/
structure ActualStressConservation (G : Points V) (T : Fin 4 → Fin 4 → V) : Prop where
  symmetric : ∀ μ ν, IsNull G (T μ ν-T ν μ)
  conserved : ∀ ν k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
    ∑ μ, deriv (fun t : ℝ => G k
      (Function.update x i (x i+t • EuclideanSpace.single μ 1))
      (Function.update u i (T μ ν))) 0=0

theorem actual_stress_div_only (h : RightAngles o G)
    (l : ActualStressConservation G T) {x : Fin k → Space} {u : Fin k → V}
    (hx : Function.Injective x) (ν : Fin 4) (p : Space) (hp : p ∉ Set.range x) :
    div (stress G T x u ν) p=0 := by
  have h0 := l.conserved ν (k+1) 0 (Fin.cons (T 0 ν) u) (Fin.cons p x)
    (Fin.cons_injective_iff.mpr ⟨hp,hx⟩)
  simp only [Fin.cons_zero,Fin.update_cons_zero] at h0
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) h0
  have hd := (stress_smooth (T:=T) (u:=u) h hx ν μ p hp).differentiableAt (by simp)
  rw [← hd.lineDeriv_eq_fderiv]
  rfl

/-- Angular divergence follows from the two local identities only;
the antisymmetric tensor is a literal null label. -/
theorem actual_centered_div_only (h : RightAngles o G)
    (l : ActualStressConservation G T) {x : Fin k → Space} {u : Fin k → V}
    (hx : Function.Injective x) (ρ σ : Fin 4) (c p : Space) (hp : p∉Set.range x) :
    div (centered G T ρ σ x u c) p=0 := by
  have hs (ν μ : Fin 4) := stress_smooth (T:=T) (u:=u) h hx ν μ p hp
  have hd (ν μ : Fin 4) := (hs ν μ).differentiableAt (by simp)
  calc
    _ = div (moment c ρ (stress G T x u σ)) p -
        div (moment c σ (stress G T x u ρ)) p := by
      unfold div centered
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [fderiv_fun_sub ((moment_smooth c ρ (hs σ μ)).differentiableAt (by simp))
        ((moment_smooth c σ (hs ρ μ)).differentiableAt (by simp))]
      rfl
    _ = stress G T x u σ ρ p-stress G T x u ρ σ p := by
      rw [moment_div _ _ (hd σ) (actual_stress_div_only h l hx σ p hp),
        moment_div _ _ (hd ρ) (actual_stress_div_only h l hx ρ p hp)]
    _ = 0 := by
      have h0 := l.symmetric ρ σ (k+1) 0 (Fin.cons (T ρ σ) u) (Fin.cons p x)
        (Fin.cons_injective_iff.mpr ⟨hp,hx⟩)
      rw [MultilinearMap.map_update_sub,Fin.update_cons_zero,Fin.update_cons_zero] at h0
      exact h0

/-- Equality of the exact integrated compact product bump tests
implies equality of the corresponding point reads. The continuity
here is only local off-diagonal continuity of the compact shell
charge and of the local field/test derivative. -/
theorem actualLocalBumpEquality
    (x : Fin k → Space) (b : ActualPointWeights x)
    (F R : (Fin k → Space) → ℂ)
    (hF : ContinuousAt F x) (hR : ContinuousAt R x)
    (hiF : ∀ q,Integrable (fun y=>(b.weight q y:ℂ)*F y))
    (hiR : ∀ q,Integrable (fun y=>(b.weight q y:ℂ)*R y))
    (source : ∀ q, (∫ y,(b.weight q y:ℂ)*F y) =
      ∫ y,(b.weight q y:ℂ)*R y) : F x=R x := by
  have h1 := actual_weighted_point_read b F hF hiF
  have h2 := actual_weighted_point_read b R hR hiR
  have he : (fun q=>∫ y,(b.weight q y:ℂ)*F y) =
    fun q=>∫ y,(b.weight q y:ℂ)*R y := funext source
  rw [he] at h1
  exact tendsto_nhds_unique h1 h2

def localMomentumRead (G : Points V) (ν : Fin 4)
    {k : ℕ} (i : Fin k) (u : Fin k → V) (y : Fin k → Space) : ℂ :=
  deriv (fun t : ℝ => G k
    (Function.update y i (y i+t • EuclideanSpace.single ν 1)) u) 0

/-- The literal local angular contact centered around a FIXED c.
At finite bump radius y_i-c orbital terms are retained, rather
than silencing them before taking the point limit. -/
def localAngularRead (G : Points V) (S : Fin 4 → Fin 4 → V → V)
    (n : Fin 4 → Fin 4 → V → ℂ) (ρ σ : Fin 4)
    {k : ℕ} (i : Fin (k+1)) (u : Fin (k+1) → V)
    (c : Space) (y : Fin (k+1) → Space) : ℂ :=
  ((y i-c) ρ:ℂ)*localMomentumRead G σ i u y -
    ((y i-c) σ:ℂ)*localMomentumRead G ρ i u y +
    G (k+1) y (Function.update u i (S ρ σ (u i))) +
    n ρ σ (u i)*G k (fun j=>y (i.succAbove j)) (fun j=>u (i.succAbove j))

/-- Original local compact momentum source gives the literal
StressLaws.momentum small-box limit, independent of global Ward. -/
theorem actualLocalMomentumFlux
    (h : RightAngles o G) (l : ActualStressConservation G T)
    (ν : Fin 4) (x : Fin k → Space) (u : Fin k → V) (i : Fin k)
    (hx : Function.Injective x) {f : Space → ℝ} (hf : Cut x i f)
    (b : ActualPointWeights x)
    (hF : ContinuousAt (fun y=>charge f (stress G T y u ν)) x)
    (hR : ContinuousAt (localMomentumRead G ν i u) x)
    (hiF : ∀ q,Integrable (fun y=>(b.weight q y:ℂ) *
      charge f (stress G T y u ν)))
    (hiR : ∀ q,Integrable (fun y=>(b.weight q y:ℂ)*localMomentumRead G ν i u y))
    (source : ∀ q, (∫ y,(b.weight q y:ℂ)*charge f (stress G T y u ν)) =
      ∫ y,(b.weight q y:ℂ)*localMomentumRead G ν i u y) :
    Tendsto (fun r=>fluxOut (fun μ p=>G (k+1) (Fin.cons p x)
      (Fin.cons (T μ ν) u)) (x i) r) (𝓝[>] 0)
      (𝓝 (localMomentumRead G ν i u x)) := by
  have he := actualLocalBumpEquality x b
    (fun y=>charge f (stress G T y u ν)) (localMomentumRead G ν i u)
      hF hR hiF hiR source
  have hn := local_flux hf (stress_smooth h hx ν) (actual_stress_div_only h l hx ν)
  have ht := (tendsto_const_nhds (x:=charge f (stress G T x u ν))).congr' hn.symm
  rw [he] at ht
  exact ht

/-- Original local compact angular source yields the exact spin plus
omitted-field number in StressLaws.spin. At x the retained orbital
term y_i−x_i is genuinely zero. -/
theorem actualLocalSpinFlux
    (h : RightAngles o G) (l : ActualStressConservation G T)
    (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ)
    (ρ σ : Fin 4) (x : Fin (k+1) → Space) (u : Fin (k+1) → V)
    (i : Fin (k+1)) (hx : Function.Injective x) {f : Space → ℝ} (hf : Cut x i f)
    (b : ActualPointWeights x)
    (hF : ContinuousAt (fun y=>charge f (centered G T ρ σ y u (x i))) x)
    (hR : ContinuousAt (localAngularRead G S n ρ σ i u (x i)) x)
    (hiF : ∀ q,Integrable (fun y=>(b.weight q y:ℂ) *
      charge f (centered G T ρ σ y u (x i))))
    (hiR : ∀ q,Integrable (fun y=>(b.weight q y:ℂ)*
      localAngularRead G S n ρ σ i u (x i) y))
    (source : ∀ q, (∫ y,(b.weight q y:ℂ)*charge f (centered G T ρ σ y u (x i))) =
      ∫ y,(b.weight q y:ℂ)*localAngularRead G S n ρ σ i u (x i) y) :
    Tendsto (fun r=>fluxOut (fun μ p=>
      ((p-x i) ρ:ℂ)*G (k+2) (Fin.cons p x) (Fin.cons (T μ σ) u) -
      ((p-x i) σ:ℂ)*G (k+2) (Fin.cons p x) (Fin.cons (T μ ρ) u)) (x i) r)
      (𝓝[>] 0) (𝓝 (G (k+1) x (Function.update u i (S ρ σ (u i))) +
        n ρ σ (u i)*G k (fun j=>x (i.succAbove j)) (fun j=>u (i.succAbove j)))) := by
  have he := actualLocalBumpEquality x b
    (fun y=>charge f (centered G T ρ σ y u (x i)))
    (localAngularRead G S n ρ σ i u (x i)) hF hR hiF hiR source
  have hn := local_flux hf (centered_smooth h hx ρ σ (x i))
    (actual_centered_div_only h l hx ρ σ (x i))
  have ht := (tendsto_const_nhds
    (x:=charge f (centered G T ρ σ x u (x i)))).congr' hn.symm
  rw [he] at ht
  simp only [localAngularRead,sub_self,PiLp.zero_apply,Complex.ofReal_zero,
    zero_mul,sub_self,zero_add] at ht
  have hh (ν : Fin 4) (p : Space) :
      coord ν p-coord ν (x i)=((p-x i) ν:ℂ) := by rw [←map_sub]; rfl
  simpa only [centered,moment,stress,hh] using ht

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actual_stress_div_only
#print axioms TargetReconstruction.Rotation.ActualOriginal.actual_centered_div_only
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualLocalMomentumFlux
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualLocalSpinFlux
