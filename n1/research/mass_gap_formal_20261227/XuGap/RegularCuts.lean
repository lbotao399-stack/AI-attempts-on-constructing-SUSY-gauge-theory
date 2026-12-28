import XuGap.IteratedEnergy

/-!
# Spectral cutoffs in the resolvent proof

Each cut maps the entire Hilbert space into the core. The energy bound
on a single cut may depend on its index. All other estimates are uniform.
-/
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {N T : Module.End ℂ D}

structure RegularCuts (N : Module.End ℂ D) where
  increasing : ∀ x, ‖x‖ ≤ ‖N x‖
  takeBand : ℕ → H →ₗ[ℂ] D
  contract : ∀ j x, ‖takeBand j x‖ ≤ ‖x‖
  hermitian : ∀ j x y, ⟪(takeBand j x : H),y⟫_ℂ = ⟪x,(takeBand j y : H)⟫_ℂ
  commute : ∀ (j : ℕ) (x : D), N (takeBand j x) = takeBand j (N x)
  low : ∀ j, ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖N (takeBand j x)‖ ≤ c * ‖x‖
  tail : ∀ (j : ℕ) (x : D), (1+(j:ℝ)) * ‖x - takeBand j x‖ ≤ ‖N x‖

variable (p : RegularCuts N)

def RegularCuts.inside (j : ℕ) : Module.End ℂ D :=
  (p.takeBand j).comp D.subtype

def RegularCuts.sandwich (j : ℕ) (T : Module.End ℂ D) : Module.End ℂ D :=
  p.inside j * T * p.inside j

def RegularCuts.lift (j : ℕ) (T : Module.End ℂ D) : H →ₗ[ℂ] D :=
  (p.inside j).comp (T.comp (p.takeBand j))

theorem RegularCuts.swap (j : ℕ) : Commute N (p.inside j) :=
  LinearMap.ext (p.commute j)

theorem RegularCuts.norm (j : ℕ) (x : D) : ‖p.inside j x‖ ≤ ‖x‖ := p.contract j x

theorem RegularCuts.norm_ep (j m : ℕ) (x : D) : ep N m (p.inside j x) ≤ ep N m x :=
  ep_commute (p.swap j) (p.norm j) m x

theorem RegularCuts.tail_ep (j m : ℕ) (x : D) :
    (1+(j:ℝ)) * ep N m (x - p.inside j x) ≤ ep N (m+1) x := by
  rw [ep,ep,map_sub,← Module.End.mul_apply,((p.swap j).pow_left _).eq,
    Module.End.mul_apply,pow_succ',Module.End.mul_apply]
  exact p.tail j _

theorem RegularCuts.bound_lift (a : TimeRegular N T) (j : ℕ) :
    ∃ K : ℝ, ∀ x, ‖p.lift j T x‖ ≤ K * ‖x‖ := by
  obtain ⟨b,hb,eb⟩ := a.estimate 0
  rw [a.base] at eb
  obtain ⟨c,_,ec⟩ := p.low j
  refine ⟨b*c,fun x => ?_⟩
  rw [mul_assoc]
  exact (p.norm j (T (p.takeBand j x))).trans
    ((eb _).trans (mul_le_mul_of_nonneg_left (ec x) hb))

theorem RegularCuts.symm_lift (ht : T.IsSymmetric) (j : ℕ) (x y : H) :
    ⟪(p.lift j T x : H),y⟫_ℂ = ⟪x,(p.lift j T y : H)⟫_ℂ := by
  change ⟪(p.takeBand j (T (p.takeBand j x)) : H),y⟫_ℂ =
    ⟪x,(p.takeBand j (T (p.takeBand j y)) : H)⟫_ℂ
  rw [p.hermitian,← p.hermitian j x]
  exact ht _ _

theorem RegularCuts.symmetric (ht : T.IsSymmetric) (j : ℕ) :
    (p.sandwich j T).IsSymmetric := fun x y => p.symm_lift ht j x y

theorem RegularCuts.solve [CompleteSpace H] (ht : T.IsSymmetric) (a : TimeRegular N T)
    (j : ℕ) (t : ℝ) : Function.Surjective (shifted (p.sandwich j T) t) := by
  obtain ⟨K,hK⟩ := p.bound_lift a j
  let B := (D.subtype.comp (p.lift j T)).mkContinuous K hK
  have hs : B.toLinearMap.IsSymmetric := p.symm_lift ht j
  intro y
  obtain ⟨x,hx⟩ := bounded_shift_surjective B hs t y
  let z : D := y - ((t : ℂ) * Complex.I) • p.lift j T x
  have hz : (z : H) = x := (eq_sub_of_add_eq hx).symm
  refine ⟨z,Subtype.ext ?_⟩
  change shifted B.toLinearMap t (z : H) = (y : H)
  rwa [hz]

#print axioms XuGap.RegularCuts.swap
#print axioms XuGap.RegularCuts.norm
#print axioms XuGap.RegularCuts.norm_ep
#print axioms XuGap.RegularCuts.tail_ep
#print axioms XuGap.RegularCuts.bound_lift
#print axioms XuGap.RegularCuts.symm_lift
#print axioms XuGap.RegularCuts.symmetric
#print axioms XuGap.RegularCuts.solve

end XuGap
