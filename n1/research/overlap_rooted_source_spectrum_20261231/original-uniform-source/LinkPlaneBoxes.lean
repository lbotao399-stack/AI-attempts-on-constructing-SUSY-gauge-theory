import TranslatedModes

/-! Limits §5 actual discrete coarse link-plane offset selection for the
canonical independent physical product boxes. Adapt the finite counting
argument of Board.planes, strengthening its output to an exact discrete
half-link witness; no coincident-position separation is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Set Step18.Canonical Step17Prep.Product Step17Prep.JointRealization Step17Prep.JointUniform
namespace Step17Prep.OriginalUniform

/-- One of p+1 candidate offsets has the required distance from ALL p
centers modulo the chosen cell length. The index itself is returned.
Unlike merely continuous offset existence, later specialization keeps
the exact underlying coarse link plane. -/
theorem discrete_plane_avoidance {p : ℕ} (c : Fin p→ℝ) (base d ℓ : ℝ)
    (hd : 0<d) (hℓ : (p+1)*d≤ℓ) :
    ∃j : Fin (p+1),∀i : Fin p,∀t : ℤ,d/2≤|c i-(base+j.val*d)-ℓ*t| := by
  classical
  by_contra! hcon
  choose i t ht using hcon
  have hcollision : ∃ j j' : Fin (p+1),j≠j'∧i j=i j' := by
    by_contra h
    have hinj : Function.Injective i := by
      intro a b hab
      by_contra hne
      exact h ⟨a,b,hne,hab⟩
    have hcard := Fintype.card_le_of_injective i hinj
    simp at hcard
  obtain ⟨j,j',hne,e⟩ := hcollision
  have h1 := abs_lt.mp (ht j)
  have h2 := abs_lt.mp (ht j')
  rw [e] at h1
  have b1 : (j.val:ℝ)≤p := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have b2 : (j'.val:ℝ)≤p := by exact_mod_cast Nat.le_of_lt_succ j'.isLt
  have b3 : (0:ℝ)≤j.val := Nat.cast_nonneg _
  have b4 : (0:ℝ)≤j'.val := Nat.cast_nonneg _
  have hp : (0:ℝ)≤p := Nat.cast_nonneg _
  have hℓ0 : 0<ℓ := lt_of_lt_of_le (by positivity) hℓ
  rcases lt_trichotomy (t j) (t j') with l|l|l
  · have hgap : (t j:ℝ)+1≤t j' := by exact_mod_cast l
    nlinarith
  · rw [l] at h1
    rcases lt_or_gt_of_ne hne with k|k
    · have hgap : (j.val:ℝ)+1≤j'.val := by exact_mod_cast (show j.val<j'.val from k)
      nlinarith
    · have hgap : (j'.val:ℝ)+1≤j.val := by exact_mod_cast (show j'.val<j.val from k)
      nlinarith
  · have hgap : (t j':ℝ)+1≤t j := by exact_mod_cast l
    nlinarith

/-- Literal offset at coarse link midpoints, with integer stride J in units
a0. Positive common margin is paid by the candidate spacing. -/
def linkOffset (a0 : ℝ) (J : ℕ) {p : ℕ} (j : Fin (p+1)) : ℝ :=
  ((j.val*J:ℕ):ℝ)*a0+a0/2

theorem linkOffset_midpoint (a0 : ℝ) (J : ℕ) {p : ℕ} (j : Fin (p+1)) :
    linkOffset a0 J j = (j.val*J+1/2:ℝ)*a0 := by
  simp [linkOffset,Nat.cast_mul]
  ring

theorem legal_link_offset {p : ℕ} (a0 ℓ δ : ℝ) (J : ℕ)
    (ha0 : 0<a0) (hδ : 0<δ) (hJ : 2*(8+δ)≤(J:ℝ)*a0) (hℓ : (p+1)*((J:ℝ)*a0)≤ℓ)
    (c : Fin p→ℝ) :
    ∃ j : Fin (p+1), 0≤linkOffset a0 J j ∧ linkOffset a0 J j<ℓ ∧
      ∀ i : Fin p,∀t : ℤ,8+δ≤|c i-linkOffset a0 J j-ℓ*t| := by
  have hd : 0<(J:ℝ)*a0 := by linarith
  have hJpos : 0<J := by
    by_contra! h
    have hz : J=0 := Nat.eq_zero_of_le_zero h
    simp [hz] at hd
  obtain ⟨j,h⟩ := discrete_plane_avoidance c (a0/2) ((J:ℝ)*a0) ℓ hd hℓ
  refine ⟨j,by unfold linkOffset; positivity,?_,?_⟩
  · have hj : (j.val:ℝ)≤p := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hja : 1≤(J:ℝ) := by exact_mod_cast hJpos
    unfold linkOffset
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (le_of_lt hd),mul_nonneg (sub_nonneg.mpr hja) ha0.le]
  · intro i t
    have hh := h i t
    rw [show linkOffset a0 J j = a0/2+j.val*((J:ℝ)*a0) by unfold linkOffset; push_cast; ring]
    exact (show 8+δ≤(J:ℝ)*a0/2 by linarith).trans hh

/-- Each actual one-position support box avoiding all physical link planes
fits ONE whole cell, with the same δ margin on both faces. -/
theorem support_in_buffered_cell (ℓ y δ c : ℝ)
    (hℓ : 0<ℓ) (_hδ : 0<δ) (h : ∀t : ℤ,8+δ≤|c-y-ℓ*t|) :
    ∃ n : ℤ,∀x : ℝ,|x-c|≤8→y+ℓ*n+δ≤x ∧ x≤y+ℓ*(n+1)-δ := by
  let n : ℤ := ⌊(c-y)/ℓ⌋
  refine ⟨n,?_⟩
  intro x hx
  have h1 := Int.floor_le ((c-y)/ℓ)
  have h2 := Int.lt_floor_add_one ((c-y)/ℓ)
  rw [le_div_iff₀ hℓ] at h1
  rw [div_lt_iff₀ hℓ] at h2
  change (n:ℝ)*ℓ≤c-y at h1
  change c-y<((n:ℝ)+1)*ℓ at h2
  have hlo := h n
  have hhi := h (n+1)
  rw [abs_of_nonneg (by linarith)] at hlo
  rw [abs_of_nonpos (by push_cast; linarith)] at hhi
  push_cast at hhi
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  constructor <;> linarith

/-- Exact four-coordinate common grid offset and positional cell assignment.
All supports can overlap, including repeated labels and coincident centers.
The image of cell has cardinality ≤ p, so grouping by cell has the exact
finite cost required by Limits §5. -/
theorem actual_boxes_legal_grid {p : ℕ} (a0 ℓ δ : ℝ) (J : ℕ)
    (ha0 : 0<a0) (hδ : 0<δ) (hJ : 2*(8+δ)≤(J:ℝ)*a0) (hℓ : (p+1)*((J:ℝ)*a0)≤ℓ)
    (v : Configuration p) (f : Fin p→JointTest 1)
    (hf : ∀i x,x∈tsupport (f i)→∀μ,|x 0 μ-v i μ|≤8) :
    ∃ (j : Fin 4→Fin (p+1)) (cell : Fin p→Fin 4→ℤ),
      (∀μ,0≤linkOffset a0 J (j μ)∧linkOffset a0 J (j μ)<ℓ) ∧
      (∀i x,x∈tsupport (f i)→∀μ,
        linkOffset a0 J (j μ)+ℓ*(cell i μ)+δ≤x 0 μ ∧
        x 0 μ≤linkOffset a0 J (j μ)+ℓ*((cell i μ)+1)-δ) ∧
      (Finset.univ.image cell).card≤p := by
  classical
  have hℓ0 : 0<ℓ := by
    have hd : 0<(J:ℝ)*a0 := by linarith
    exact lt_of_lt_of_le (by positivity) hℓ
  choose j hj0 hjℓ hjsep using fun μ : Fin 4=>legal_link_offset a0 ℓ δ J ha0 hδ hJ hℓ (fun i=>v i μ)
  choose cell hcell using fun (i : Fin p) (μ : Fin 4)=>
    support_in_buffered_cell ℓ (linkOffset a0 J (j μ)) δ (v i μ) hℓ0 hδ (hjsep μ i)
  refine ⟨j,cell,fun μ=>⟨hj0 μ,hjℓ μ⟩,?_,?_⟩
  · intro i x hx μ
    exact hcell i μ (x 0 μ) (hf i x hx μ)
  · exact Finset.card_image_le.trans (by simp)

/-- Exact schedule in Limits §3: reciprocal coarse spacing 32·3^s,
cell side 3^k/2, hence every sufficiently large selected period 3^i has
an even number of cells on each axis. Choose the integer stride and one
cell size depending only on p, δ and the original coarse spacing, NOT
the independently translated positions. -/
theorem actual_grid_size_exists (s p : ℕ) (δ : ℝ) (_hδ : 0<δ) :
    let a0 : ℝ := ((32:ℝ)*3^s)⁻¹
    ∃ J k : ℕ, let ℓ : ℝ := (3:ℝ)^k/2
      0<a0 ∧ 2*(8+δ)≤(J:ℝ)*a0 ∧ (p+1)*((J:ℝ)*a0)≤ℓ ∧ 4*δ<ℓ ∧
      (∃ n : ℕ,ℓ=n*a0) ∧
      (∀ i : ℕ, k ≤ i → ∃ M : ℕ, Even M ∧ (3:ℝ)^i = M * ℓ) := by
  dsimp only
  let a0 : ℝ := ((32:ℝ)*3^s)⁻¹
  have ha0 : 0<a0 := by dsimp [a0]; positivity
  obtain ⟨J,hJ⟩ := exists_nat_ge (2*(8+δ)/a0)
  have hJ' := (div_le_iff₀ ha0).mp hJ
  obtain ⟨k,hK⟩ := pow_unbounded_of_one_lt
    (2*max ((p+1)*((J:ℝ)*a0)) (4*δ+1)) (by norm_num : 1<(3:ℝ))
  have h1 := le_max_left ((p+1)*((J:ℝ)*a0)) (4*δ+1)
  have h2 := le_max_right ((p+1)*((J:ℝ)*a0)) (4*δ+1)
  refine ⟨J,k,ha0,hJ',by linarith,by linarith,?_,?_⟩
  · refine ⟨16*3^(k+s),?_⟩
    push_cast
    rw [pow_add]
    field_simp
    ring
  · intro i hi
    refine ⟨2*3^(i-k),by simp,?_⟩
    push_cast
    have he : (3:ℝ)^i=(3:ℝ)^(i-k)*3^k := by rw [←pow_add,Nat.sub_add_cancel hi]
    rw [he]
    ring

end Step17Prep.OriginalUniform
