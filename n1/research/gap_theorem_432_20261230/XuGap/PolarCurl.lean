import XuGap.CircleGradient

/-!
# The curl vanishes in the quotient by the estimated errors

The proof uses only two circle identities on each transfer patch.
They need not have the same primitive.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {A : 𝓢(Momentum,ℂ) →ₗ[ℂ] SpinForm Y}

variable {χ : CompactTransfer}

def PolarFrame.localForm (F : PolarFrame) (A : 𝓢(Momentum,ℂ) →ₗ[ℂ] SpinForm Y)
    (χ : CompactTransfer) (h : tsupport χ.f ⊆ F.region) :=
  polarForm A F.z
    (χ.pole (spinLine F.z) (fun _ e => (h e).1.1.1))
    (χ.pole (spinOther F.z) (fun _ e => (h e).1.1.2))

theorem PolarFrame.recovery (F : PolarFrame)
    (h : tsupport χ.f ⊆ F.region)
    (p : CircleGradient A F.first.w) (q : CircleGradient A F.second.w)
    (u z : WeylPair) :
    A χ.test u z z = F.localForm A χ h u z z := by
  let hn := fun k (hk : k ∈ tsupport χ.f) => (h hk).1.1.1
  let hs := fun k (hk : k ∈ tsupport χ.f) => (h hk).1.1.2
  have a {x : WeylPair} := p.interpolates (u := x) F.first.north F.first.south hn hs
  have b {x : WeylPair} := q.interpolates (u := x) F.second.north F.second.south hn hs
  apply sub_eq_zero.mp
  exact F.determines (A χ.test - F.localForm A χ h)
    (a (spinLine_ne _) F.first.north hn)
    (a (spinOther_ne _) F.first.south hs)
    (a (circleSpin_ne _ _) F.first.plus (fun _ hk => (h hk).1.2.1))
    (a (circleSpin_ne _ _) F.first.minus (fun _ hk => (h hk).1.2.2))
    (b (circleSpin_ne _ _) F.second.plus (fun _ hk => (h hk).2.1))
    (b (circleSpin_ne _ _) F.second.minus (fun _ hk => (h hk).2.2)) u z

theorem pole_exchange (p u v z : WeylPair)
    (h : ∀ k ∈ tsupport χ.f, ⟪k,spinRay p⟫_ℝ ≠ 0) :
    (((χ.symbol u z).pole p (fun k hk => h k (χ.symbol_support u z hk))).symbol v z).test =
    (((χ.symbol v z).pole p (fun k hk => h k (χ.symbol_support v z hk))).symbol u z).test := by
  apply SchwartzMap.ext
  intro k
  change χ.f k * spinSymbol k u z * (↑⟪k,spinRay p⟫_ℝ : ℂ)⁻¹ * spinSymbol k v z =
    χ.f k * spinSymbol k v z * (↑⟪k,spinRay p⟫_ℝ : ℂ)⁻¹ * spinSymbol k u z
  ring

theorem PolarFrame.curl (F : PolarFrame) (h : tsupport χ.f ⊆ F.region)
    (p : CircleGradient A F.first.w) (q : CircleGradient A F.second.w)
    (u v z : WeylPair) :
    A (χ.symbol u z).test v z z = A (χ.symbol v z).test u z z := by
  rw [F.recovery ((χ.symbol_support u z).trans h) p q,
    F.recovery ((χ.symbol_support v z).trans h) p q]
  simp only [localForm,polarForm,LinearMap.add_apply,poleForm_apply]
  rw [pole_exchange (χ := χ) (spinLine F.z) u v z (fun _ hk => (h hk).1.1.1),
      pole_exchange (χ := χ) (spinOther F.z) u v z (fun _ hk => (h hk).1.1.2)]

theorem symbol_subdivision {n : ℕ} (g : Fin n → CompactTransfer)
    (h : ∀ k, ∑ i, (g i).f k = χ.f k) (u z : WeylPair) :
    (χ.symbol u z).test = ∑ i, ((g i).symbol u z).test := by
  apply SchwartzMap.ext
  intro k
  rw [schwartz_sum_eval]
  change χ.f k * spinSymbol k u z = ∑ i, (g i).f k * spinSymbol k u z
  rw [← Finset.sum_mul,h]

theorem eliminate_gradient (h : 0 ∉ tsupport χ.f)
    (p : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → CircleGradient A w)
    (u v z : WeylPair) :
    A (χ.symbol u z).test v z z = A (χ.symbol v z).test u z z := by
  obtain ⟨n,g,F,hg,he⟩ := polar_subdivision χ h
  let L (x : WeylPair) : SpinForm Y →ₗ[ℂ] Y :=
    { toFun := fun B => B x z z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change L v (A _) = L u (A _)
  rw [symbol_subdivision g he u z,symbol_subdivision g he v z,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (F i).curl (fun _ hk => (hg i hk).2)
    (p _ (F i).first.unit (F i).first.spatial)
    (p _ (F i).second.unit (F i).second.spatial) u v z

end XuGap
