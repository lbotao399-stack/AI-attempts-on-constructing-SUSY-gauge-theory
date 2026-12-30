import StripBound.Arrangement

/-! Fill the unused strips with vacuum factors. No period is required to be a dyadic multiple. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
variable {n : ℕ} {Y : ℝ}
variable {b₀ : Board D A ℓ i 𝒰}
theorem Laid.empty (b₀ : Board D A ℓ i 𝒰) (t : ℝ) (n : ℕ) : Laid b₀ t n [] 1 := by
  intro u hu
  have hh := List.sublist_nil.mp hu
  subst u
  let j : Ticket := ([],1)
  refine ⟨List.replicate n j,List.length_replicate,?_,empty_place rfl _ _ _ _,?_⟩
  · intro k hk
    have e := (List.mem_replicate.mp hk).2
    subst k
    exact ⟨Slab.nil _ _ _ _ _ _,zero_lt_one,Copies.empty b₀.rules.empty _ _ _ _ _⟩
  simp [List.map_replicate,List.prod_replicate,toll,j]

theorem Laid.fill (h : Laid b₀ (-(tr.side i/2)) (2*b₀.H) w X) :
    RawCharge D i 𝒰 w X := by
  let C := X / toll (sizeAt D i 𝒰) w
  have p := toll_pos b₀.rules.pos w
  refine ⟨C,?_,(div_mul_cancel₀ _ p.ne').le⟩
  intro u hu
  obtain ⟨x,hx,q,r,s⟩ := h u hu
  have e : stack 0 ℓ (tr.side i) Prod.fst x = u := r
  obtain ⟨safe,z⟩ := placed b₀ q hx
  rw [e] at safe z
  exact ⟨b₀.settled b₀.pos safe,z.trans ((le_div_iff₀ p).2 s)⟩

theorem Laid.pad (h : Laid b₀ (-(n*ℓ)) (2*n) w X) (k : n ≤ b₀.H) :
    RawCharge D i 𝒰 w X := by
  let T := -(tr.side i/2)
  let m := b₀.H - n
  have r : m + n = b₀.H := Nat.sub_add_cancel k
  have e : T + (m:ℝ)*ℓ = -(n*ℓ) := by
    have a : (m:ℝ) + n = b₀.H := by exact_mod_cast r
    unfold T
    rw [b₀.width.side,← a]
    ring
  rw [← e] at h
  have first := (Laid.empty b₀ T m).join h
  have all := first.join (Laid.empty b₀ _ m)
  rw [List.nil_append,List.append_nil,one_mul,mul_one,
    show m+2*n+m = 2*b₀.H by omega] at all
  exact Laid.fill all

theorem Laid.single {κ : ℝ} {A' : Finset Label}
    (gap : b₀.gap ≤ κ) (sub : A' ⊆ A)
    (hw : Slab A' (tr.side i) κ 0 t (t+ℓ) w) (c : 0 < C)
    (p : ∀ u, u.Sublist w →
      Copies D.θ 0 ℓ (tr.side i) b₀.H (sizeAt D i 𝒰) (slide 0 (-t) u) C)
    (cost : C * toll (sizeAt D i 𝒰) w ≤ Y) :
    Laid b₀ t 1 w Y := by
  intro u hu
  let j : Ticket := (slide 0 (-t) u,C)
  have s : Slab A' (tr.side i) κ 0 t (t+ℓ) u :=
    ⟨fun q hq => hw.labels _ (hu.subset hq),hw.sep.sublist hu,
      fun q hq => hw.own _ (hu.subset hq),fun ν ne q hq => hw.transverse ν ne q (hu.subset hq)⟩
  have e : Priced b₀ j := by
    refine ⟨?_,c,p u hu⟩
    change Slab _ _ _ _ _ _ (slide 0 (-t) u)
    simpa only [add_neg_cancel,add_right_comm t ℓ,zero_add] using
      (s.weaken gap sub).slide_by (-t)
  refine ⟨[j],rfl,fun k hk => (List.mem_singleton.1 hk).symm ▸ e,?_,?_⟩
  · rw [place_single]
    change slide 0 t (slide 0 (-t) u) = u
    rw [slide_twice,add_neg_cancel,slide_zero]
  simpa only [List.map_singleton,List.prod_singleton] using cost

#print axioms StripBound.Laid.empty
#print axioms StripBound.Laid.fill
#print axioms StripBound.Laid.pad
#print axioms StripBound.Laid.single

end StripBound
end
