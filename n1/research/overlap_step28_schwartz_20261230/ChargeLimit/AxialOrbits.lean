import ChargeLimit.AxialFrame

/-! Odd bilinears on the vacuum sectors. Their pairwise products
are fixed by the even readings, so a single nonzero odd reading
distinguishes the two possible signs. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.GNS.Split
open Physical Ordered
variable {m : Word → ℂ} {k : ℕ} {u v : Word} (A : Split m k)

lemma sector_cluster (i : Fin A.n) (u v : Word) :
    Tendsto (clusterValue (A.M i) u v) atTop (𝓝 (A.M i u * A.M i v)) := by
  rw [← A.number]
  exact (A.basic i).cluster u v

variable (hf : AxialFrame m) (hz : AxialZeros m)
include hf hz

theorem odd_product (hu : OddProduct u) (hv : OddProduct v) (i j : Fin A.n) :
    A.M i u * A.M i v = A.M j u * A.M j v := by
  have he (t : Fin A.n) (x : X) : A.M t (joined x u v) = m (joined x u v) :=
    A.even_common hf hz (hu.1.joined hv.1 x)
      (by simpa only [joined,shiftWord,List.length_append,List.length_map] using hu.2.add_odd hv.2) t
  apply tendsto_nhds_unique (A.sector_cluster i u v)
  apply (A.sector_cluster j u v).congr
  intro n
  simp only [clusterValue,spread,he]

theorem two_signs (hu : OddProduct u) (i j : Fin A.n) :
    A.M i u = A.M j u ∨ A.M i u = -A.M j u := by
  have h := A.odd_product hf hz hu hu i j
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [pow_two,pow_two,h])

theorem pivot {i : Fin A.n} (hu : OddProduct u) (hn : A.M i u ≠ 0) :
    Function.Injective (fun j => A.M j u) := by
  obtain ⟨r,w,hg,hw⟩ := hf
  intro j j' he
  have hn' : A.M j u ≠ 0 := by
    have hp := A.odd_product ⟨r,w,hg,hw⟩ hz hu hu i j
    exact left_ne_zero_of_mul (hp ▸ mul_ne_zero hn hn : A.M j u * A.M j u ≠ 0)
  apply A.separate hg
  intro t
  rcases hw t with ht | ht
  · rw [ht,A.unit,A.unit]
  have hp := A.odd_product ⟨r,w,hg,hw⟩ hz hu ht j j'
  change A.M j u = A.M j' u at he
  rw [← he] at hp
  exact mul_left_cancel₀ hn' hp

omit hz in
theorem distinguish {i j : Fin A.n} (hne : i ≠ j) :
    ∃ w, CompactWord w ∧ OddProduct w ∧ A.M i w ≠ A.M j w := by
  obtain ⟨r,w,hg,hw⟩ := hf
  by_contra! h
  apply hne
  refine A.separate hg (fun t => ?_)
  rcases hw t with ht | ht
  · rw [ht,A.unit,A.unit]
  exact h _ (hg.compact t) ht

theorem cover {i j : Fin A.n} (hne : i ≠ j) :
    (Finset.univ : Finset (Fin A.n)) = {i,j} ∧
      ∃ w, CompactWord w ∧ OddProduct w ∧ A.M i w ≠ 0 ∧ A.M j w = -A.M i w := by
  obtain ⟨w,hw,ho,hd⟩ := A.distinguish hf hne
  have hn := (A.two_signs hf hz ho j i).resolve_left (Ne.symm hd)
  have hi : A.M i w ≠ 0 := by intro he; rw [he,neg_zero] at hn; exact hd (he.trans hn.symm)
  have hu := A.pivot hf hz ho hi
  refine ⟨le_antisymm ?_ (Finset.subset_univ _),w,hw,ho,hi,hn⟩
  intro t _
  rw [Finset.mem_insert,Finset.mem_singleton]
  rcases A.two_signs hf hz ho t i with ht | ht
  · exact Or.inl (hu ht)
  exact Or.inr (hu (ht.trans hn.symm))

end ChargeLimit.GNS.Split
