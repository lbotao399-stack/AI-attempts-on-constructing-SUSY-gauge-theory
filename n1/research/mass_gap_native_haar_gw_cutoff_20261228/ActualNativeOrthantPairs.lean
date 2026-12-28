import Mathlib
namespace XuGap.ActualNativeOrthantPairs
noncomputable section
open scoped BigOperators

def up : ℕ ↪ ℤ:=⟨Int.ofNat,by intro a b h; exact Int.ofNat.inj h⟩
def down : ℕ ↪ ℤ:=⟨fun n=>-(n:ℤ)-1,by intro a b h;change -(a:ℤ)-1=-(b:ℤ)-1 at h;omega⟩

theorem alias_partition (k:ℕ):
    Finset.Icc (-(k:ℤ)) (k:ℤ)=((Finset.range k).map up ∪ (Finset.range k).map down) ∪ {(k:ℤ)}:=by
  ext r
  simp only [Finset.mem_Icc,Finset.mem_union,Finset.mem_map,Finset.mem_range,Finset.mem_singleton,up,down,Function.Embedding.coeFn_mk,Int.ofNat_eq_coe]
  constructor
  · intro h
    by_cases hr:0≤r
    · by_cases he:r=(k:ℤ)
      · exact Or.inr he
      · have hr0:(r.toNat:ℤ)=r:=Int.toNat_of_nonneg hr
        exact Or.inl (Or.inl ⟨r.toNat,by omega,hr0⟩)
    · have hr0:((-r-1).toNat:ℤ)=-r-1:=Int.toNat_of_nonneg (by omega)
      exact Or.inl (Or.inr ⟨(-r-1).toNat,by omega,by omega⟩)
  · rintro ((⟨n,hn,rfl⟩|⟨n,hn,rfl⟩)|rfl) <;> omega

theorem alias_disjoint_pairs (k:ℕ):Disjoint ((Finset.range k).map up) ((Finset.range k).map down):=by
  apply Finset.disjoint_left.mpr
  intro r hr hs
  obtain ⟨a,ha,ha'⟩:=Finset.mem_map.mp hr
  obtain ⟨b,hb,hb'⟩:=Finset.mem_map.mp hs
  change (a:ℤ)=r at ha'
  change -(b:ℤ)-1=r at hb'
  omega

theorem alias_disjoint_top (k:ℕ):Disjoint ((Finset.range k).map up ∪ (Finset.range k).map down) {(k:ℤ)}:=by
  apply Finset.disjoint_left.mpr
  intro r hr hs
  have h:=Finset.mem_singleton.mp hs
  rcases Finset.mem_union.mp hr with h1|h1
  · obtain ⟨a,ha,ha'⟩:=Finset.mem_map.mp h1
    have ha0:=Finset.mem_range.mp ha
    change (a:ℤ)=r at ha'
    omega
  · obtain ⟨a,ha,ha'⟩:=Finset.mem_map.mp h1
    change -(a:ℤ)-1=r at ha'
    omega

/-- Exact original centered odd alias pairing. There is one unmatched
nonnegative endpoint, no artificial asymptotic alias count. -/
theorem centered_pair_nonneg (k:ℕ) (F:ℤ→ℝ)
    (hp:∀ r:ℕ,r<k→0≤F (r:ℤ)+F (-(r:ℤ)-1))
    (ht:0≤F (k:ℤ)):0≤∑ r∈Finset.Icc (-(k:ℤ)) (k:ℤ),F r:=by
  classical
  rw [alias_partition,Finset.sum_union (alias_disjoint_top k),Finset.sum_singleton,
    Finset.sum_union (alias_disjoint_pairs k),Finset.sum_map,Finset.sum_map]
  change 0≤(∑ r∈Finset.range k,F (r:ℤ))+(∑ r∈Finset.range k,F (-(r:ℤ)-1))+F (k:ℤ)
  rw [←Finset.sum_add_distrib]
  exact add_nonneg (Finset.sum_nonneg fun r hr=>hp r (Finset.mem_range.mp hr)) ht

#print axioms XuGap.ActualNativeOrthantPairs.alias_partition
#print axioms XuGap.ActualNativeOrthantPairs.alias_disjoint_pairs
#print axioms XuGap.ActualNativeOrthantPairs.alias_disjoint_top
#print axioms XuGap.ActualNativeOrthantPairs.centered_pair_nonneg
end
end XuGap.ActualNativeOrthantPairs
