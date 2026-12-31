import ActualCompactStressRead432

/-! Literal upper current box-flux provider for #2295, from
the original compact local Ward source on actual centered labels
plus scalar unit if needed. Uses RightAngles only, not Euclidean
or reconstructed Minkowski fields. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Matrix Paper Complex MeasureTheory Filter Flux.Bump Rotation.Boxes
open scoped Topology ContDiff BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {o : Ops V} {G : Points V} {k : ℕ}

/-- Exact weighted current point field is a stress-column-shaped
linear label, solely to reuse compact insertion continuity.
This is not an identification of the physical tensors. -/
theorem actualWeightedCurrentRead (J : Fin 4 → V)
    (x : Fin k → Space) (u : Fin k → V) :
    field G J x u =
      stress G (fun μ (_ : Fin 4)=>weight μ • J μ) x u 0 := by
  funext μ p
  unfold field corr stress
  have h := (G (k+1) (Fin.cons p x)).map_update_smul (Fin.cons (J μ) u)
    (0 : Fin (k+1)) (weight μ) (J μ)
  simpa only [Fin.update_cons_zero,smul_eq_mul] using h.symm

/-- Current divergence before full rotations, derived from the
literal Euclidean-time I conservation weights of LabelLaws. -/
theorem actualCurrentDivOnly (h : RightAngles o G) (J : Fin 4 → V)
    (hc : Conserved G J) {x : Fin k → Space} {u : Fin k → V}
    (hx : Function.Injective x) {p : Space} (hp : p∉Set.range x) :
    div (field G J x u) p=0 := by
  have hh := hc (k+1) 0 (Fin.cons (J 0) u) (Fin.cons p x)
    (Fin.cons_injective_iff.mpr ⟨hp,hx⟩)
  simp only [Fin.cons_zero,Fin.update_cons_zero] at hh
  have hz := congrArg (fun z : ℂ=>-I*z) hh
  simp only [Finset.mul_sum,mul_zero] at hz
  refine Eq.trans (Finset.sum_congr rfl fun μ _=>?_) hz
  have hd : DifferentiableAt ℝ (corr G J x u μ) p :=
    (stress_smooth (T:=fun μ (_:Fin 4)=>J μ) (u:=u) h hx 0 μ p hp).differentiableAt (by simp)
  unfold field
  rw [fderiv_const_mul hd,smul_apply,smul_eq_mul,←hd.lineDeriv_eq_fderiv,←mul_assoc]
  have hw : weight μ = -I*(if μ=3 then I else 1) := by
    by_cases hm : μ=3 <;> simp [weight,hm]
  rw [hw]
  rfl

/-- Target boxFlux is exactly weighted exterior box charge.
No extra phase or multiplication of the variation label. -/
theorem actualWeightedBoxFlux (J : Fin 4 → V) (c : Space) (r : ℝ)
    (x : Fin k → Space) (u : Fin k → V) :
    fluxOut (field G J x u) c r = boxFlux G J c r x u := by
  unfold fluxOut boxFlux
  refine Finset.sum_congr rfl fun μ _=>?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro p _
  simp only [field,corr,weight]
  ring

/-- The original compact current source gives precisely the
upper local small box needed by #2295, retaining parity on every
field to the left. The scalar contact, when present, is already
part of the actual label D v on the enlarged carrier. -/
theorem actualLocalUpperFlux
    (h : RightAngles o G) (J : Fin 4 → V) (D : V →ₗ[ℂ] V)
    (hc : Conserved G J) (x : Fin k → Space) (u : Fin k → V)
    (i : Fin k) (hx : Function.Injective x)
    {f : Space → ℝ} (hf : Cut x i f) (b : ActualPointWeights x)
    (hiF : ∀ q,Integrable (fun y=>(b.weight q y:ℂ) *
      charge f (field G J y u)))
    (hiR : ∀ q,Integrable (fun y=>(b.weight q y:ℂ)*
      G k y (hit o D i u)))
    (source : ∀ q, (∫ y,(b.weight q y:ℂ)*charge f (field G J y u)) =
      ∫ y,(b.weight q y:ℂ)*G k y (hit o D i u)) :
    Tendsto (fun r=>boxFlux G J (x i) r x u) (𝓝[>] 0)
      (𝓝 (G k x (hit o D i u))) := by
  have hconst (j : Fin k) : ∃ a : ℝ, f =ᶠ[𝓝 (x j)] (fun _=>a) := by
    by_cases hj : j=i
    · subst j
      exact ⟨1,hf.one⟩
    · exact ⟨0,hf.zero j hj⟩
  have hF : ContinuousAt (fun y=>charge f (field G J y u)) x := by
    simp_rw [actualWeightedCurrentRead]
    exact actualMomentumChargeContinuous h _ x u hx 0 hf.smooth hf.compact hconst
  have hR : ContinuousAt (fun y=>G k y (hit o D i u)) x :=
    ((h.smooth k (hit o D i u)).continuousOn x hx).continuousAt
      (actual_open_config.mem_nhds hx)
  have he := actualLocalBumpEquality x b
    (fun y=>charge f (field G J y u)) (fun y=>G k y (hit o D i u))
    hF hR hiF hiR source
  have hu (μ : Fin 4) (p : Space) (hp : p∉Set.range x) :
      ContDiffAt ℝ ∞ (field G J x u μ) p := by
    rw [actualWeightedCurrentRead]
    exact stress_smooth h hx 0 μ p hp
  have hn := local_flux hf hu (fun p hp=>actualCurrentDivOnly h J hc hx hp)
  have ht := (tendsto_const_nhds (x:=charge f (field G J x u))).congr' hn.symm
  rw [he] at ht
  simpa only [actualWeightedBoxFlux] using ht

/-- Exact label derivative/conservation supplies the weighted
conservation needed before rotation reconstruction. -/
theorem actualConservedFromLabels
    (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V)
    (δ δstar : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ)
    (l : LabelLaws G j d δ δstar z y w) (α : Fin 4) :
    Conserved G (fun μ=>j (current z y μ α)) := by
  intro k i u x hx
  have hn := l.conserved α k i u x hx
  rw [MultilinearMap.map_update_sum] at hn
  simp only [MultilinearMap.map_update_smul,smul_eq_mul] at hn
  have hd (μ : Fin 4) :=
    (l.derivative μ (j (current z y μ α)) k i u x hx).deriv
  simpa only [hd] using hn

/-- Full actual upper local flux input, before high rotations.
The per-alpha vacuum scalar is the actual selected e=0 source;
the compact local tests are exactly original separated Ward
test identities with true parity and scalar unit carrier. -/
theorem actualFluxLawsFromCompact
    (h : RightAngles o G)
    (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V)
    (δ δstar : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ)
    (l : LabelLaws G j d δ δstar z y w)
    (vac : ∀ α,G 1 0 (fun _=>δ α (o.star (j (current z y 3 (Fin.castAdd 2 α)))))=0)
    (compact : ∀ α k (x : Fin k → Space) (u : Fin k → V) (i : Fin k),
      Function.Injective x →
      ∃ f : Space → ℝ, Cut x i f ∧
        ∃ b : ActualPointWeights x,
          (∀ q, Integrable (fun y' => (b.weight q y':ℂ)*
            charge f (field G (fun μ=>j (current z y μ (Fin.castAdd 2 α))) y' u))) ∧
          (∀ q, Integrable (fun y'=>(b.weight q y':ℂ)*G k y' (hit o (δ α) i u))) ∧
          (∀ q, (∫ y',(b.weight q y':ℂ)*
            charge f (field G (fun μ=>j (current z y μ (Fin.castAdd 2 α))) y' u)) =
            ∫ y',(b.weight q y':ℂ)*G k y' (hit o (δ α) i u))) :
    FluxLaws o G j δ z y where
  vacuum := vac
  flux := by
    intro α k u x hx i
    obtain ⟨f,hf,b,hiF,hiR,hs⟩ := compact α k x u i hx
    exact actualLocalUpperFlux h (fun μ=>j (current z y μ (Fin.castAdd 2 α)))
      (δ α) (actualConservedFromLabels j d δ δstar z y w l (Fin.castAdd 2 α))
        x u i hx hf b hiF hiR hs

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualWeightedCurrentRead
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualCurrentDivOnly
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualLocalUpperFlux
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualConservedFromLabels
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualFluxLawsFromCompact
