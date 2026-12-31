import TargetReconstruction.AlgebraFromLower.CalcA

/-! Differentiating a test product and integrating by parts on disjoint supports. -/

namespace TargetReconstruction.LowerAlgebra
open Complex MeasureTheory Filter Paper TargetReconstruction.Words TargetReconstruction.Lower
open scoped Topology ContDiff
noncomputable section
namespace A_Calc

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
  {W : Word V → ℂ} {G : Points V} {k : ℕ}

def tests (g : Fin k → Test) (x : Fin k → Space) := ∏ j, g j (x j)

theorem diffTests (g : Fin k → Test) : Differentiable ℝ (tests g) := by
  suffices ContDiff ℝ 1 (tests g) from this.differentiable (by simp)
  apply contDiff_prod (f := fun i (x : Fin k → Space) => g i (x i))
  intro i _
  exact ((g i).smooth 1).comp (f := fun x : Fin k → Space => x i) (by fun_prop)

theorem movePoint (x : Fin k → Space) (i : Fin k) (t : ℝ) (z : Space) :
    x + t • (Pi.single i z : Fin k → Space) = Function.update x i (x i + t • z) := by
  ext1 j
  by_cases e : j = i <;> simp [e]

theorem diffSlot (g : Fin k → Test) (i : Fin k) (μ : Fin 4) (x : Fin k → Space) :
    fderiv ℝ (tests g) x (Pi.single i (Cone.axis μ)) =
      tests (Function.update g i (der μ (g i))) x := by
  rw [← (diffTests g x).lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  let p := ∏ j ∈ Finset.univ \ {i}, g j (x j)
  have he (t : ℝ) : tests g (x + t • (Pi.single i (Cone.axis μ) : Fin k → Space)) =
      g i (x i + t • Cone.axis μ) * p := by
    rw [movePoint]
    let y := Function.update x i (x i + t • Cone.axis μ)
    have e := Assembly.product_update g y i (g i)
    rw [Function.update_eq_self] at e
    unfold tests
    rw [e]
    congr 1
    · simp [y]
    · apply Finset.prod_congr rfl
      intro j hj
      have hn : j ≠ i := by simpa using (Finset.mem_sdiff.mp hj).2
      simp [y, hn]
  unfold HasLineDerivAt
  simp only [he]
  change HasDerivAt _ (∏ j, Function.update g i (der μ (g i)) j (x j)) _
  rw [Assembly.product_update, der, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have ht : HasDerivAt (fun t : ℝ => g i (x i + t • Cone.axis μ))
      (fderiv ℝ (g i) (x i) (Cone.axis μ)) 0 :=
    (g i).differentiableAt.hasFDerivAt.hasLineDerivAt _
  exact ht.mul_const p

theorem testInt (s : Smooth W G) {v : Fin k → V} {g : Fin k → Test}
    (h : Disjoined (word v g)) (w : Fin k → V) :
    Integrable (fun x => tests g x * G k x w) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := Assembly.box g) ?_).mp
  · exact ((diffTests g).continuous.continuousOn.mul
      ((s.smooth k w).continuousOn.mono fun _ hx => Assembly.injective h hx)).integrableOn_compact
        (Assembly.compact_box h)
  · exact fun _ hx => Assembly.mem_box (left_ne_zero_of_mul hx)

variable {d : Fin 4 → V →ₗ[ℂ] V}

theorem byParts (s : Smooth W G) (hd : Cone.Derives G d)
    {v : Fin k → V} {g : Fin k → Test} (h : Disjoined (word v g)) (i : Fin k) (μ : Fin 4) :
    W (word (Function.update v i (d μ (v i))) g) =
      -W (word v (Function.update g i (der μ (g i)))) := by
  let F := fun x => G k x v
  let z : Fin k → Space := Pi.single i (Cone.axis μ)
  let w := Function.update v i (d μ (v i))
  let g' := Function.update g i (der μ (g i))
  have hg' : Disjoined (word v g') := Assembly.restrict h
    (Assembly.below_update (fun _ => Set.Subset.rfl) (SchwartzMap.tsupport_lineDerivOp_subset _ _))
  have inj : ∀ x ∈ tsupport (tests g), Function.Injective x := by
    intro x hx
    apply Assembly.injective h
    exact closure_minimal (fun _ hp => Assembly.mem_box hp) (Assembly.compact_box h).isClosed hx
  have df (x) (hx : Function.Injective x) : DifferentiableAt ℝ F x :=
    ((s.smooth k v).contDiffAt ((Periodic.Point.inj_open k).mem_nhds hx)).differentiableAt (by simp)
  have e1 : (fun x => tests g x * fderiv ℝ F x z) = fun x => tests g x * G k x w := by
    funext x
    by_cases hp : tests g x = 0
    · simp [hp]
    have hx := inj x (subset_tsupport _ hp)
    congr 1
    rw [← (df x hx).lineDeriv_eq_fderiv]
    apply HasLineDerivAt.lineDeriv
    have e := hd μ (v i) k i v x hx
    rw [Function.update_eq_self] at e
    simpa only [HasLineDerivAt, F, z, w, movePoint] using e
  have e2 : (fun x => fderiv ℝ (tests g) x z * F x) = fun x => tests g' x * G k x v :=
    funext fun x => congrArg (· * F x) (diffSlot g i μ x)
  have ib := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := tests g) (g := F) (v := z)
    (by rw [e2]; exact testInt s hg' v) (by rw [e1]; exact testInt s h w)
    (testInt s h v) (fun x _ => diffTests g x) (fun x hx => df x (inj x hx))
  rw [evalWord s (labels w h), evalWord s hg']
  rw [e1, e2] at ib
  exact ib

theorem derivative (s : Smooth W G) (hd : Cone.Derives G d)
    (μ : Fin 4) (a : V) (u u' : Word V) (f : Test) (h : Disjoined (u ++ (a,f) :: u')) :
    W (u ++ (d μ a,f) :: u') = -W (u ++ (a,der μ f) :: u') := by
  obtain ⟨k,i,v,g,rfl,rfl,hw⟩ := slot u u' a f
  rw [← hw, Function.update_eq_self, Function.update_eq_self] at h
  rw [← hw, ← hw, Function.update_eq_self, Function.update_eq_self]
  exact byParts s hd h i μ

end A_Calc
end
end TargetReconstruction.LowerAlgebra
