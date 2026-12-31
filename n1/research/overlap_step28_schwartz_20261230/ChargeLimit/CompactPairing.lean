import ChargeLimit.WordOperators

/-! The scalar adjoint recursion for compact words, with any two
translation-invariant vectors in the outer slots. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS
variable {T : QuantumTheory} {W : SectorBase T}

lemma fixed_ext (g h : Fixed W → ℂ) (hg : Continuous g) (hh : Continuous h)
    (hl : ∀ x y, g (x+y) = g x+g y) (hs : ∀ x y, h (x+y) = h x+h y)
    (ha : ∀ (t : ℂ) x, g (t • x) = t * g x) (hb : ∀ (t : ℂ) x, h (t • x) = t * h x)
    (he : ∀ x : Fixed W, (x:T.H) ∈ Accessible T → g x = h x) : ∀ x, g x = h x := by
  let M : Submodule ℂ (Fixed W) :=
    { carrier := {x | g x = h x}
      zero_mem' := he 0 (Accessible T).zero_mem
      add_mem' := fun {x y} hx hy => (hl x y).trans ((congrArg₂ (·+·) hx hy).trans (hs x y).symm)
      smul_mem' := fun c x hx => (ha c x).trans ((congrArg (c*·) hx).trans (hb c x).symm) }
  have hm : M = ⊤ := fixed_span W (isClosed_eq hg hh)
    (fun w hw => he _ (projected_accessible W (local_product T hw).1))
  exact fun x => (show x ∈ M by rw [hm]; trivial)

namespace Family
variable (F : Family W)

def reading (x y : Fixed W) (w : Word) : ℂ := ⟪x,F.matrix w y⟫_ℂ

lemma read_back (u v : Word) (x y : Fixed W) :
    entry (F.reading x y) u v = ⟪(x:T.H),F.lift (GNS.back u (ket v)) y⟫_ℂ := by
  induction u generalizing v with
  | nil =>
    change ⟪x,F.matrix v y⟫_ℂ = ⟪(x:T.H),F.lift (ket v) y⟫_ℂ
    rw [lift_ket,matrix_apply,project,(translations W).inner_P]
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    simp only [entry,ih,GNS.back,Module.End.mul_apply,reverseField,LinearMap.sum_apply,
      LinearMap.smul_apply,prepend_ket,map_sum,map_smul,sum_apply,smul_apply,
      inner_sum,inner_smul_right]

lemma compact_pairing {u v : Word} (hu : CompactWord u) (hv : CompactWord v)
    (x y : Fixed W) : entry (F.reading x y) u v = ⟪F.apply u x,F.apply v y⟫_ℂ := by
  rw [read_back]
  symm
  refine fixed_ext (W:=W) (fun t => ⟪F.apply u x,F.apply v t⟫_ℂ)
    (fun t => ⟪(x:T.H),F.lift (GNS.back u (ket v)) t⟫_ℂ)
    (continuous_const.inner (F.apply v).continuous) (continuous_const.inner
      (F.lift _).continuous)
    (by intros; rw [map_add,inner_add_right]) (by intros; rw [map_add,inner_add_right])
    (by intros; rw [map_smul,inner_smul_right]) (by intros; rw [map_smul,inner_smul_right]) ?_ y
  intro t ht
  let K := kinBase W
  have ha := (local_product T hu).2
  have hb := (local_product T hv).1
  have he : Adj (polynomial T (GNS.back u (ket v))) (reverseProduct T v * product T u) := by
    rw [polynomial_back,polynomial_ket]
    exact (product_adj K u).symm.mul (product_adj K v)
  obtain ⟨p,_,_,ht',h₁,h₂⟩ := ht _ _ hb (ha.mul hb)
  have hl := (F.image v t).limit W (product_adj K v) ht' h₁ (F.apply u x)
  have hr := F.lift_image he t
  rw [polynomial_back,polynomial_ket] at he
  refine tendsto_nhds_unique (hl.congr' ?_) (hr.limit W he ht' h₂ (x:T.H))
  exact Eventually.of_forall fun n => F.image u x (product T v (p n))

end Family
end ChargeLimit.Vacua
