import ActualOldNativeBoundRadialReference432
import ActualOldNativeBoundOriginalComputedColumns432

/-! Bind literal original one-step numeric M_s (Columns (4),(5)) to
the exact NativeBound.Local S constructor. Every normalized original
column and incoming average is the same actual source. The leading
and lower analytic error receipts are still genuine fixed-stage
physical marked estimates in the native fixed coordinate norm. -/
noncomputable section
open scoped BigOperators NativeBound Classical
open Function ReadingFit LatticeGap LevelFlow NativeFlow NativeBound
namespace ActualOldVisiblePhysical432

theorem actualNativeBoundLocal_fromOriginalColumns432
    {d : ℕ} (S : Layer Field d)
    (D : Family Field _) (Mmain : ∀ n, Module.End ℂ (Field n))
    (Mlow : ∀ n, Field n →ₗ[ℂ] Inputs Field false n)
    (H : ∀ n, Module.End ℂ (Field n))
    (L ε C : ℝ) (hL : 1≤L) (hSpace : ‖S.spacing‖=L)
    (hD : ∀ n, 0<n → n≤d → normalized S.tests.read n (D n))
    (hEq : ∀ n,0<n→n≤d→∀ v : Field n,
      S.incoming n v = spanMap D false n (Mlow n v)+D n (Mmain n v))
    (hBij : ∀ n,0<n→n≤d→Bijective (Mmain n))
    (hε : 0≤ε) (hC : 0≤C)
    (hLead : ∀ n,0<n→n≤d→∀ v : Field n,
      ‖((L^((n:ℝ)/2):ℝ):ℂ) • Mmain n v-H n v‖≤ε*‖v‖)
    (hLow : ∀ n,0<n→n≤d→∀ v : Field n,∀ j : Menu false n,
      ‖((L^((n:ℝ)/2):ℝ):ℂ) • Mlow n v j‖≤ε*‖v‖)
    (hRef : Reference H C d) (hMargin : C*(ceiling Unit d*ε)≤1/2) :
    Local S C := by
  obtain ⟨_,_,hm⟩ := actualOriginalComputedColumns432 S.tests S.incoming D Mmain Mlow d hD hEq hBij
  have hScale : ∀ n : ℕ, ((Real.sqrt ‖S.spacing‖:ℝ):ℂ)^n =
      ((L^((n:ℝ)/2):ℝ):ℂ) := by
    intro n
    rw [hSpace,←Complex.ofReal_pow,Real.sqrt_eq_rpow,
      ←Real.rpow_mul_natCast (zero_le_one.trans hL)]
    congr 2
    ring
  refine ⟨ε,H,⟨hε,?_,?_⟩,hRef,hC,hMargin⟩
  · intro n hn hnd v
    rw [hScale,(hm n hn hnd).1]
    exact hLead n hn hnd v
  · intro n hn hnd v j
    rw [hScale,(hm n hn hnd).2]
    exact hLow n hn hnd v j

end ActualOldVisiblePhysical432
