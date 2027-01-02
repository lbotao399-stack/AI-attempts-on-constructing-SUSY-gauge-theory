import MeasurableMaximum.All

/-! Every nonzero ordered word has a simultaneous injective assignment of its rows to nonvanishing coordinates. -/
namespace XuGap.NestedWindows
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 OrderedBound
open scoped Matrix Matrix.Norms.L2Operator
variable {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (F : Fin k → Fin N → ℂ)

theorem inject (h : orderedWord N k A F ≠ 0) :
    ∃ f : Fin k ↪ Fin N, ∀ i, F i (f i) ≠ 0 := by
  have v : k ≤ N ∧ (N-k)%2=0 := by
    by_contra a
    by_cases e : N = 0
    · have y : k ≠ 0 := by omega
      simp [orderedWord,e,y] at h
    simp [orderedWord,e,a] at h
  have e : k + ((N-k)/2)*2=N := by omega
  rw [read e,OrderedBound.sum] at h
  rw [div_eq_mul_inv] at h
  obtain ⟨π,_,t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h)
  refine ⟨⟨fun i => π (blocks e (.inl i)),fun i j a =>
    Sum.inl.inj ((blocks e).injective (π.injective a))⟩,fun i a => ?_⟩
  have y : sources e F π = 0 := Finset.prod_eq_zero (Finset.mem_univ i) a
  exact t (by rw [y,mul_zero,zero_mul])

theorem rotated (h : orderedWord N k A F ≠ 0)
    (T : Matrix (Fin N) (Fin N) ℂ) (e : Tᴴ*T=1) :
    ∃ f : Fin k ↪ Fin N, ∀ i, (F i ᵥ* T) (f i) ≠ 0 := by
  apply inject (Tᵀ*A*T) (rotate F T)
  rw [RelativeWord.all_degrees]
  exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [phase T e]; exact one_ne_zero)) h

end

/-! Every nonzero ordered word admits distinct Gram modes in the prescribed windows, also at singular fields. -/
section
open ActualFiniteSU2OverlapU01 Matrix MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open SpectralWindows (splitAt)
open PairedCells (cell)
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (b : Fin k → ℝ) (m : Monotone b)
local notation "N" => slotCount n
local notation "D" => overlap U
local notation "G" => gaugeDensity β U
local notation "J" => Equiv.symm (slotOrder n)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "V" => Matrix.submatrix (Subtype.val (ModeProduct.frame (overlap U))) (Equiv.symm (slotOrder n)) (Equiv.symm (slotOrder n))
local notation "W" => fieldWord U masslessTuning k

def project (A : Config n) (i : Fin k) := cell A (splitAt (b i)) true

def modes (u : ℝ) := Finset.univ.filter (fun j => Real.sqrt (d j) ≤ u)

def event (n : ℕ) [NeZero n] (b : Fin k → ℝ) :=
  {A : Config n | ∀ i, i.val < (modes A (b i)).card}

omit [NeZero n] in
theorem row (v : Slot n → ℂ) (M : Op n) :
    (v ∘ J) ᵥ* M.submatrix J J = (v ᵥ* M) ∘ J := by
  funext j
  exact (J).sum_comp (fun l => v l * M l (J j))

theorem nonzero (v : Slot n → ℂ) (i : Fin k) (h : v ᵥ* project b U i = v)
    (l : Fin N) (p : ((v ∘ J) ᵥ* V) l ≠ 0) : J l ∈ modes U (b i) := by
  let f (x : ℝ) := if splitAt (b i) x = true then (1:ℝ) else 0
  have e : (v ∘ J) ᵥ* (project b U i).submatrix J J = v ∘ J := by rw [row,h]
  have t := congrArg (fun x => (x ᵥ* V) l) e
  change (((v ∘ J) ᵥ* (cfc f (star D*D)).submatrix J J) ᵥ* V) l = _ at t
  rw [vecMul_vecMul,MaximumWord.frame_action,← vecMul_vecMul,vecMul_diagonal] at t
  simp only [modes,Finset.mem_filter,Finset.mem_univ,true_and]
  by_contra y
  exact p (by simpa [f,splitAt,y] using t.symm)

theorem distinct (F : Fin k → Slot n → ℂ) (t : ∀ i, F i ᵥ* project b U i = F i)
    (h : W F ≠ 0) :
    ∃ p : Fin k ↪ Slot n, ∀ i, p i ∈ modes U (b i) := by
  obtain ⟨p,a⟩ := rotated _ _ h V (MaximumWord.unitary D J J)
  exact ⟨p.trans (J).toEmbedding,fun i => nonzero U b (F i) i (t i) (p i) (a i)⟩

include m in
theorem necessary (F : Fin k → Slot n → ℂ) (t : ∀ i, F i ᵥ* project b U i = F i)
    (h : W F ≠ 0) : U ∈ event n b := by
  obtain ⟨p,a⟩ := distinct U b F t h
  intro i
  have y : (Finset.Iic i).map p ⊆ modes U (b i) := by
    intro j hj
    obtain ⟨l,v,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (a l)).2.trans (m (Finset.mem_Iic.mp v))⟩
  have z := Finset.card_le_card y
  rw [Finset.card_map,Fin.card_Iic] at z
  exact z

end

/-! If every initial segment fits, the ordered maximizing rows obey all window constraints. Ties at any endpoint are retained. -/
section
open ActualFiniteSU2OverlapU01 Matrix MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open SpectralWindows (splitAt)
open PairedCells (cell)
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (b : Fin k → ℝ) (m : Monotone b)
local notation "N" => slotCount n
local notation "D" => overlap U
local notation "G" => gaugeDensity β U
local notation "J" => Equiv.symm (slotOrder n)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "V" => Matrix.submatrix (Subtype.val (ModeProduct.frame (overlap U))) (Equiv.symm (slotOrder n)) (Equiv.symm (slotOrder n))
local notation "W" => fieldWord U masslessTuning k
variable (lo : 2 ≤ n) (even : Even n) (hk : Even k)
local notation "Y" => Fin k → Slot n → ℂ
local notation "T" => MaximumWord.order U

def density := (event n b).indicator (fun A => ModeProduct.density β A k) U

theorem fits (h : U ∈ event n b) : k ≤ N := by
  by_cases v : k = 0
  · omega
  let i : Fin k := ⟨k-1,by omega⟩
  have y := (h i).trans_le (Finset.card_le_univ _)
  rw [Fintype.card_congr (slotOrder n),Fintype.card_fin] at y
  change k-1 < N at y
  omega

theorem ordered (u : k ≤ N) (h : U ∈ event n b) (i : Fin k) :
    Real.sqrt (d (T (Fin.castLE u i))) ≤ b i := by
  by_contra a
  have r : modes U (b i) ⊆ Finset.univ.filter (fun j => ((T).symm j).val < i.val) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra y
    have c := MaximumWord.monotone U
      (show Fin.castLE u i ≤ (T).symm j from le_of_not_gt y)
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at c
    exact a ((Real.sqrt_le_sqrt c).trans (Finset.mem_filter.mp hj).2)
  have z := Finset.card_le_card r
  rw [MaximumWord.size T (i.isLt.le.trans u)] at z
  exact (h i).not_ge z

include m in
theorem upper (F : Y) (p : ∀ i, length (F i) ≤ 1)
    (t : ∀ i, F i ᵥ* project b U i = F i) :
    ‖(G : ℂ) * W F‖ ≤ density β U b := by
  by_cases h : U ∈ event n b
  · rw [density,Set.indicator_of_mem h]
    exact MeasurableMaximum.upper β U F p
  have y : W F = 0 := by
    by_contra e
    exact h (necessary U b m F t e)
  rw [density,Set.indicator_of_notMem h,y,mul_zero,norm_zero]

include lo even hk in
theorem point :
    ∃ F : Y, (∀ i, length (F i) ≤ 1) ∧ (∀ i, F i ᵥ* project b U i = F i) ∧
      (G : ℂ) * W F = (density β U b : ℂ) := by
  by_cases h : U ∈ event n b
  · rw [density,Set.indicator_of_mem h]
    by_cases a : k = 0
    · subst k
      obtain ⟨F,p,e⟩ := MeasurableMaximum.point β U lo even hk
      exact ⟨F,p,fun i => i.elim0,e⟩
    rw [ModeProduct.density,Complex.ofReal_mul]
    by_cases g : G = 0
    · exact ⟨fun _ => 0,fun _ => MeasurableMaximum.length_zero.trans_le zero_le_one,
        fun _ => zero_vecMul _,by simp [g]⟩
    have u := fits U b h
    obtain ⟨F,v,t,o⟩ := MaximumWord.maximum β U g hk u
    have e (i : Fin k) : F i ᵥ* project b U i = F i := by
      rw [project,cell,t]
      simp [splitAt,ordered U b u h i]
    obtain ⟨R,p,c,w⟩ := MeasurableMaximum.positive U (Nat.pos_of_ne_zero a)
      F (fun i => (v i).le) _ e
    exact ⟨R,p,c,by rw [w,o]⟩
  have a : 0 < k := Nat.pos_of_ne_zero fun e => h (by subst k; exact fun i => i.elim0)
  exact ⟨fun _ => 0,fun _ => MeasurableMaximum.length_zero.trans_le zero_le_one,
    fun _ => zero_vecMul _,by rw [density,Set.indicator_of_notMem h,
      MeasurableMaximum.empty U a,mul_zero,Complex.ofReal_zero]⟩

end

end
end XuGap.NestedWindows
#print axioms XuGap.NestedWindows.inject
#print axioms XuGap.NestedWindows.rotated
#print axioms XuGap.NestedWindows.project
#print axioms XuGap.NestedWindows.modes
#print axioms XuGap.NestedWindows.event
#print axioms XuGap.NestedWindows.row
#print axioms XuGap.NestedWindows.nonzero
#print axioms XuGap.NestedWindows.distinct
#print axioms XuGap.NestedWindows.necessary
#print axioms XuGap.NestedWindows.density
#print axioms XuGap.NestedWindows.fits
#print axioms XuGap.NestedWindows.ordered
#print axioms XuGap.NestedWindows.upper
#print axioms XuGap.NestedWindows.point
