import ChargeLimit.MinorCover

/-! Embed a color or a spin-color vector in the full fermion space
without increasing its Euclidean norm. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator InnerProductSpace
open InnerProductSpace

lemma field_single (p : Component N) :
    field N (EuclideanSpace.single p 1) = gluino p := by
  change ExteriorAlgebra.ι ℂ (EuclideanSpace.single p (1:ℂ)).ofLp =
    ExteriorAlgebra.ι ℂ (Pi.single p 1 : Component N → ℂ)
  congr 1

lemma gluino_cover (p : Component N) : Cover (gluino p) 1 := by
  simpa only [field_single,EuclideanSpace.single,PiLp.norm_single,norm_one] using
    Cover.linear (N:=N) (EuclideanSpace.single p 1)

variable {ι : Type} [Fintype ι] {p : ι → Component N}

def embed (p : ι → Component N) (v : ι → ℂ) : Vector N :=
  WithLp.toLp 2 (Function.extend p v (fun _ => 0))

lemma embed_sq (hp : Function.Injective p) (v : ι → ℂ) :
    ‖embed p v‖^2 = ∑ i, ‖v i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  symm
  refine Fintype.sum_of_injective p hp _ _ ?_ ?_
  · intro q h
    change ‖Function.extend p v (fun _ => 0) q‖^2 = 0
    rw [Function.extend_apply' _ _ _ h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  intro i
  change _ = ‖Function.extend p v (fun _ => 0) (p i)‖^2
  rw [hp.extend_apply]

lemma embed_field (hp : Function.Injective p) (v : ι → ℂ) :
    field N (embed p v) = ∑ i, v i • gluino (p i) := by
  classical
  have he : (embed p v).ofLp = ∑ i, v i • (Pi.single (p i) 1 : Component N → ℂ) := by
    funext q
    rw [Finset.sum_apply]
    change Function.extend p v (fun _ => 0) q = _
    by_cases h : q ∈ Set.range p
    · obtain ⟨i,rfl⟩ := h
      rw [hp.extend_apply,Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [Pi.smul_apply,Pi.single_eq_of_ne (hp.ne (Ne.symm hj)),smul_zero]
      exact fun hn => (hn (Finset.mem_univ _)).elim
    rw [Function.extend_apply' _ _ _ h]
    symm
    exact Finset.sum_eq_zero fun j _ => by
      rw [Pi.smul_apply,Pi.single_eq_of_ne (fun e => h ⟨j,e.symm⟩),smul_zero]
  change ExteriorAlgebra.ι ℂ (embed p v).ofLp = _
  simp only [he,map_sum,map_smul]
  rfl

end ChargeLimit.Minor
