import ChargeLimit.TurningPair

/-! The spectator inequalities hold for a uniform interval of angles
on a compact test support. No separation between spectators on the
real edge is required. -/
noncomputable section
open Paper Filter Set
open scoped Topology Real
namespace ChargeLimit.Rotation
open Ordered
variable {k : ℕ} {i j : Fin k} {t : ℝ} {K : Set (Points k)}

lemma uniform_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {U : Set Y} {g : ℝ × X → Y}
    (hc : IsCompact K) (ho : IsOpen U) (hg : Continuous g)
    (h : ∀ x ∈ K, g (0,x) ∈ U) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ K, g (r,x) ∈ U := by
  have he : ({(0:ℝ)} : Set ℝ) ×ˢ K ⊆ g ⁻¹' U := by
    rintro ⟨r,x⟩ ⟨hr,hx⟩
    change r = 0 at hr
    subst r
    exact h x hx
  obtain ⟨s,d,hs,_,h0,hd,hu⟩ := generalized_tube_lemma isCompact_singleton hc
    (ho.preimage hg) he
  filter_upwards [hs.mem_nhds (h0 (mem_singleton 0))] with r hr
  exact fun x hx => hu (show (r,x) ∈ s ×ˢ d from ⟨hr,hd hx⟩)

def others (i j : Fin k) : Set (ComplexPoints k) :=
  {z | ∀ a b, a < b → ¬(a=i ∧ b=j) → z ∈ inside a b}

lemma others_open (i j : Fin k) : IsOpen (others i j) := by
  have ht (a b : Fin k) : IsOpen (inside a b) := by
    simp only [inside,Set.setOf_and]
    unfold lorentzForm
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  simp only [others,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => ht a b

lemma join_pair {z : ComplexPoints k} (h : z ∈ others i j) (hp : z ∈ inside i j) :
    z ∈ tube k := by
  intro a b hab
  by_cases hn : a=i ∧ b=j
  · obtain ⟨rfl,rfl⟩ := hn
    exact hp
  exact h a b hab hn

lemma angular_continuous (σ : Fin k → Fin k) :
    Continuous (fun p : ℝ × ComplexPoints k => chartAt p.1 σ p.2) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro μ
  fin_cases μ <;> simp [chartAt,Wedge.move,Wedge.motion,angle] <;> fun_prop

lemma small_others (hij : i.val + 1 = j.val) (ht : 0 < t) (hc : IsCompact K)
    (σ : Fin k → Fin k) :
    ∀ᶠ θ in 𝓝 (0:ℝ), ∀ x ∈ K, chartAt θ id (tied j t 0 (x ∘ σ)) ∈ others i j := by
  have h : Continuous (fun p : ℝ × Points k => tied j t 0 (p.2 ∘ σ)) :=
    (tied_continuous j t).comp (continuous_const.prodMk (continuous_pi fun a =>
      (continuous_apply (σ a)).comp continuous_snd))
  refine uniform_open hc (others_open i j) ((angular_continuous id).comp
    (continuous_fst.prodMk h)) ?_
  intro x _
  change chartAt 0 id (tied j t 0 (x ∘ σ)) ∈ others i j
  simp only [chartAt,angle,Complex.ofReal_zero,zero_mul,Wedge.move_zero,Function.comp_id]
  intro a b hab hn
  apply tied_inside
  simp only [zero_mul,add_zero]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast date_lt hij hab hn) ht

theorem small_windows (hij : i.val + 1 = j.val) (ht : 0 < t) (hc : IsCompact K)
    (hw : ∀ x ∈ K, InWedge i j x) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ x ∈ K, tied j t 0 x ∈ window θ id ∧
      tied j t 0 (x ∘ Equiv.swap i j) ∈ window (-θ) id := by
  have hn : Tendsto (fun θ : ℝ => -θ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos),
    nhdsWithin_le_nhds (small_others hij ht hc id),
    hn.eventually (small_others hij ht hc (Equiv.swap i j))] with θ hθ hπ ha hb
  intro x hx
  have he := (hw x hx).turn hij t (Real.sin_pos_of_pos_of_lt_pi hθ hπ)
  exact ⟨join_pair (ha x hx) he.1,join_pair (hb x hx) he.2⟩

end ChargeLimit.Rotation
