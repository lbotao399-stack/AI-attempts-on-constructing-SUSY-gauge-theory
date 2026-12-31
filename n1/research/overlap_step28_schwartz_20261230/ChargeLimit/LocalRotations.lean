import ChargeLimit.RotatedExchange
import ChargeLimit.LocalTests

/-! Pass from pairs fitting a single rotated wedge to arbitrary
strictly spacelike separated compact supports. The two localizations
are finite and use no regularity of a chosen rotation as a function
of the displacement. -/
noncomputable section
open Paper Filter Set
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Physical Physical.Frames Reconstruction
variable {f g : Test} {x y : X}

lemma open_relation {S : X → X → Prop} (ho : IsOpen {p : X × X | S p.1 p.2}) (h : S x y) :
    ∃ U V, U ∈ 𝓝 x ∧ IsOpen V ∧ y ∈ V ∧ ∀ u ∈ U, ∀ v ∈ V, S u v := by
  have hp : (x,y) ∈ {p : X × X | S p.1 p.2} := h
  obtain ⟨U,V,hu,hx,hv,hy,hh⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds hp)
  exact ⟨U,V,hu.mem_nhds hx,hv,hy,fun u h v h' => hh (show (u,v) ∈ U ×ˢ V from ⟨h,h'⟩)⟩

lemma wedge_open (A : Spin) :
    IsOpen {p : X × X | |(L A (p.1-p.2)) 3| < (L A (p.1-p.2)) 2} := by
  have hc (μ : Fin 4) : Continuous (fun p : X × X => (L A (p.1-p.2)) μ) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) μ).comp
      ((L A).continuous.comp (continuous_fst.sub continuous_snd))
  exact isOpen_lt (hc 3).abs (hc 2)

lemma local_orientation (h : lorentzForm (x-y) (x-y) < 0) :
    ∃ (A : Spin) (U V : Set X), SpatialSpin A ∧ U ∈ 𝓝 x ∧ IsOpen V ∧ y ∈ V ∧
    ∀ u ∈ U, ∀ v ∈ V, |(L A (u-v)) 3| < (L A (u-v)) 2 := by
  obtain ⟨A,hA,ha⟩ := orient h
  obtain ⟨U,V,hh⟩ := open_relation (x:=x) (y:=y)
    (S:=fun u v => |(L A (u-v)) 3| < (L A (u-v)) 2) (wedge_open A) ha
  exact ⟨A,U,V,hA,hh⟩

lemma uniform_orientation (hg : HasCompactSupport (⇑g))
    (h : ∀ y ∈ tsupport g, lorentzForm (x-y) (x-y) < 0) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ tsupport g, ∃ V ∈ 𝓝 y, ∃ A : Spin, SpatialSpin A ∧
      ∀ f g : Test, tsupport f ⊆ U → tsupport g ⊆ V → Fits A f g := by
  let I := ↥(tsupport g)
  choose A U V hA hu hv hy hw using fun z : I => local_orientation (h z z.property)
  obtain ⟨s,hs⟩ := hg.isCompact.elim_finite_subcover V hv fun y h' =>
    mem_iUnion.mpr ⟨⟨y,h'⟩,hy ⟨y,h'⟩⟩
  have he : ∀ᶠ u in 𝓝 x, ∀ z ∈ s, u ∈ U z :=
    (eventually_all_finset _).mpr fun z _ => hu z
  refine ⟨_,he,fun y h' => ?_⟩
  obtain ⟨z,hz,hy'⟩ := mem_iUnion₂.mp (hs h')
  refine ⟨V z,(hv z).mem_nhds hy',A z,hA z,?_⟩
  exact fun _ _ hf hg u h v h' => hw z u (hf h z hz) v (hg h')

theorem local_pair (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hs : Spacelike f g) (F : Test → Test → ℂ)
    (hl : IsForm (fun a => F a g)) (hr : ∀ a, IsForm (F a))
    (h : ∀ (A : Spin), SpatialSpin A → ∀ a b : Test, HasCompactSupport (⇑a) →
      HasCompactSupport (⇑b) → Fits A a b → F a b = 0) : F f g = 0 := by
  refine local_tests (f:=f) (F:=fun a => F a g) hf hl fun x hx => ?_
  obtain ⟨U,hu,he⟩ := uniform_orientation hg (hs x hx)
  refine ⟨U,hu,fun a ha ha' => local_tests (f:=g) (F:=F a) hg (hr a) fun y hy => ?_⟩
  obtain ⟨V,hv,A,hA,hw⟩ := he y hy
  refine ⟨V,hv,fun b hb hb' => h A hA a b ?_ ?_ (hw a b ha' hb')⟩
  · exact hf.isCompact.of_isClosed_subset (isClosed_tsupport _) ha
  exact hg.isCompact.of_isClosed_subset (isClosed_tsupport _) hb

end ChargeLimit.Rotation
