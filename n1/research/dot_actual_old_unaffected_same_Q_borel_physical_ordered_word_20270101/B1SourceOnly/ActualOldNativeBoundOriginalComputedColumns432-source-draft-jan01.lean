import NativeBound.Supply

/-! The native computed M_s main/lower blocks are the literal original
Columns (4) numbers, not another family passing numerical bounds.
Use the exact actual incoming average, normalized original returned
columns and full profile equality. No covariance assumption needed. -/
noncomputable section
open scoped BigOperators NativeBound Classical
open Function ReadingFit LatticeGap LevelFlow NativeFlow NativeBound
namespace ActualOldVisiblePhysical432

variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable (T : Tests X Field) (B D : Family Field X)
variable (Mmain : ∀ n, Module.End ℂ (Field n))
variable (Mlow : ∀ n, Field n →ₗ[ℂ] Inputs Field false n)

theorem actualOriginalLowerMain432 (n : ℕ)
    (hMenu : OnMenu T.read D false n)
    (hD : normalized T.read n (D n))
    (hEq : ∀ v : Field n,
      B n v = spanMap D false n (Mlow n v) + D n (Mmain n v)) :
    T.lower D n (B n)=Mlow n ∧
    T.diagonal D n (B n)=Mmain n ∧
    T.leftover D n (B n)=(D n).comp (Mmain n) := by
  have hLower : T.lower D n (B n)=Mlow n := by
    ext v
    change fit T.read D false n (B n v)=Mlow n v
    symm
    apply hMenu.unique.mp
    rw [hEq,map_add,hD.2,add_zero]
  have hRest : T.leftover D n (B n)=(D n).comp (Mmain n) := by
    ext v
    change B n v - spanMap D false n (T.lower D n (B n) v)=D n (Mmain n v)
    rw [hLower,hEq,add_sub_cancel_left]
  refine ⟨hLower,?_,hRest⟩
  ext v
  change T.read n (T.leftover D n (B n) v 0)=Mmain n v
  rw [hRest]
  exact hD.1 _

theorem actualOriginalLowerSpanCongr432 (D' : Family Field X) (n : ℕ)
    (hSame : ∀ j, 0<j → j<n → D' j=D j) :
    spanMap D' false n = spanMap D false n := by
  apply Finset.sum_congr rfl
  intro i _
  rw [insert,insert,hSame _ (valid i).1 (reduced i)]

/-- Literal original triangular weighted columns, preserving all
proper profile coordinates in Menu false n, even tied total order.
No arbitrary chosen column normalized only at its top. -/
theorem actualOriginalComputedColumns432 (d : ℕ)
    (hD : ∀ n, 0<n → n≤d → normalized T.read n (D n))
    (hEq : ∀ n, 0<n → n≤d → ∀ v : Field n,
      B n v = spanMap D false n (Mlow n v)+D n (Mmain n v))
    (hBij : ∀ n, 0<n → n≤d → Bijective (Mmain n)) :
    (∀ n, 0<n → n≤d → T.build B d n=D n) ∧
    T.works B d ∧
    ∀ n, 0<n → n≤d →
      mainBlock T B n=Mmain n ∧ restBlock T B n=Mlow n := by
  induction d with
  | zero =>
      refine ⟨?_,?_,?_⟩ <;> intro n h <;> omega
  | succ d ih =>
      obtain ⟨hBuild,hWorks,hBlocks⟩:=ih
        (fun n hn hnd=>hD n hn (by omega))
        (fun n hn hnd=>hEq n hn (by omega))
        (fun n hn hnd=>hBij n hn (by omega))
      let n := d+1
      have hn : 0<n := by omega
      have hnn : n≤d+1 := le_rfl
      have hOld : ∀ j,0<j→j<n→T.build B d j=D j :=
        fun j hj hlt=>hBuild j hj (by omega)
      have hSpan := actualOriginalLowerSpanCongr432 D (T.build B d) n hOld
      have hMenu : OnMenu T.read (T.build B d) false n := by
        intro i
        rw [hOld _ (valid i).1 (reduced i)]
        exact normalized_iff.mp (hD _ (valid i).1 (by have := level_le i; omega))
      have hL : T.lower (T.build B d) n (B n)=Mlow n := by
        ext v
        change fit T.read (T.build B d) false n (B n v)=_
        symm
        apply hMenu.unique.mp
        rw [hSpan,hEq n hn hnn,map_add,(hD n hn hnn).2,add_zero]
      have hRest : T.leftover (T.build B d) n (B n)=(D n).comp (Mmain n) := by
        ext v
        change B n v - spanMap (T.build B d) false n
          (T.lower (T.build B d) n (B n) v)=_
        rw [hL,hSpan,hEq n hn hnn,add_sub_cancel_left]
        rfl
      have hM : T.diagonal (T.build B d) n (B n)=Mmain n := by
        ext v
        change T.read n (T.leftover (T.build B d) n (B n) v 0)=_
        rw [hRest]
        exact (hD n hn hnn).1 _
      have hCurrent : Bijective (T.diagonal (T.build B d) n (B n)) := by
        rw [hM]; exact hBij n hn hnn
      have hNew : T.build B (d+1) n=D n := by
        rw [T.here B hCurrent]
        ext v
        obtain ⟨a,rfl⟩ := hCurrent.2 v
        rw [T.next_at,hRest,hM]
        rfl
      refine ⟨?_,?_,?_⟩
      · intro j hj hle
        by_cases he:j=n
        · simpa [he] using hNew
        · rw [T.keep B (show j≤d by omega)]
          exact hBuild j hj (by omega)
      · intro j hlt
        by_cases e:j=d
        · simpa [e] using hCurrent
        · exact hWorks j (by omega)
      · intro j hj hle
        by_cases e:j=n
        · subst j
          simpa [mainBlock,restBlock,n] using And.intro hM hL
        · exact hBlocks j hj (by omega)

end ActualOldVisiblePhysical432
