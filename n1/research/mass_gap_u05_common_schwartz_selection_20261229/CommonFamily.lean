import XuGap.CommonExtend
import XuGap.CommonRegions

/-!
# One subsequence for a countable family of test functionals

After the subsequence is chosen, it works on every rational cell
where a tail bound and slot subtraction hold. The proof constructs
the countable family of arguments before using any of those bounds.
-/

noncomputable section
open Filter Topology
namespace XuGap.CommonOS

theorem family {J : Type} [Countable J] (k : J → ℕ) (X : ∀ j, ℕ → Tests (k j) → ℂ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧
    ∀ j (p : Cell (k j)), Control (slab p) (X j) →
      (∀ᶠ n in atTop, SubSlot (slab p) (X j n)) →
      ∀ f, Fits (slab p) f → Settles (fun n => X j (c n) f) := by
  classical
  choose u hu using fun j (p : Cell (k j)) i => sample (slab p i) (slab_compact p i)
  let I := Σ j, Cell (k j) × (Fin (k j) → ℕ)
  let Y := fun n (t : I) => X t.1 n (fun i => u t.1 t.2.1 i (t.2.2 i))
  obtain ⟨c,hc,h⟩ := diagonal Y
  refine ⟨c,hc,fun j p hb hs => ?_⟩
  obtain ⟨C,s,he⟩ := hb
  refine all_slots (slab p) (fun n => X j (c n))
    ⟨C,s,hc.tendsto_atTop.eventually he⟩ (hc.tendsto_atTop.eventually hs)
    (u j p) (hu j p) (fun a => h ⟨j,p,a⟩ ?_)
  refine ⟨C * ∏ i, size s (u j p i (a i)),?_⟩
  filter_upwards [he] with n hn
  exact hn _ (fun i => (hu j p i).1 (a i))

variable {k : ℕ} {K : Region k} {X : ℕ → Tests k → ℂ} {Y : Tests k → ℂ}

theorem subslot_limit (h : ∀ f, Fits K f → Tendsto (fun n => X n f) atTop (𝓝 (Y f)))
    (hs : ∀ᶠ n in atTop, SubSlot K (X n)) : SubSlot K Y := by
  intro f hf i g hg
  have a := (h f hf).sub (h _ (hf.replace i hg))
  have b := h _ (hf.replace i (sub_support (hf i) hg))
  refine tendsto_nhds_unique (a.congr' ?_) b
  filter_upwards [hs] with n hn
  exact hn f hf i g hg

theorem control_limit {C : ℝ} {s : Orders}
    (h : ∀ f, Fits K f → Tendsto (fun n => X n f) atTop (𝓝 (Y f)))
    (hb : ∀ᶠ n in atTop, ∀ f, Fits K f → ‖X n f‖ ≤ C * ∏ j, size s (f j)) :
    ∀ f, Fits K f → ‖Y f‖ ≤ C * ∏ j, size s (f j) := by
  intro f hf
  exact le_of_tendsto (h f hf).norm (hb.mono (fun _ hn => hn f hf))

theorem fits_ordered {f : Tests k} {p : Cell k} (h : Fits (slab p) f) :
    Ordered f := by
  obtain ⟨_,ε,hε,_,he⟩ := slab_bounds p
  exact ⟨fun i => (slab_compact p i).of_isClosed_subset isClosed_closure (h i),
    fun i j hij x hx y hy => (lt_add_of_pos_right _ hε).trans_le
      (he i j hij x (h i hx) y (h j hy))⟩

#print axioms XuGap.CommonOS.family
#print axioms XuGap.CommonOS.subslot_limit
#print axioms XuGap.CommonOS.control_limit
#print axioms XuGap.CommonOS.fits_ordered

end XuGap.CommonOS
