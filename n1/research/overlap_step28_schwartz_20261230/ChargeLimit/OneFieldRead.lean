import ChargeLimit.OneFieldBudget
import ChargeLimit.ScreenEquations
import ChargeLimit.MeanTests

/-! The batch readings are continuous even off the positive cone. Both the word list and its coefficients may vary. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Screen
variable {ι : Type} {l : Filter ι} {M : ι → Word → ℂ} {X : ι → Fit} {x : Fit}

def atFit (m : Word → ℂ) (c : Clause B) (x : Fit) := read m (x 0) (x 1) (x 2) c

theorem moving (hm : Wordwise l M m) (hx : Tendsto X l (𝓝 x)) (c : Clause B) :
    Tendsto (fun n => atFit (M n) c (X n)) l (𝓝 (atFit m c x)) := by
  have hz := tendsto_pi_nhds.mp hx 0
  have hy := tendsto_pi_nhds.mp hx 1
  rcases c with _|i|⟨n,f,d,i,j⟩
  · exact ((Complex.continuous_ofReal.tendsto _).comp (clock_limit hm hz hy)).const_mul 2
  · exact (Complex.continuous_ofReal.tendsto _).comp
      (error_limit hm hz hy (tendsto_pi_nhds.mp hx 2) i.1 i.2.1 i.2.2)
  have L (α : Fin 2) : Motion l (fun t => actL (X t 0) (X t 1) α n d f)
      (actL (x 0) (x 1) α n d f) := ((moves_left hz hy α (innerIndex n)).delta (constant (prepend d f))
    (sign (parity d))) (steady (ket []))
  have R (α : Fin 2) : Motion l (fun t => actR (X t 0) (X t 1) α n d f)
      (actR (x 0) (x 1) α n d f) := ((moves_right hz hy α (innerIndex n)).delta (constant (prepend d f))
    (sign (parity d))) (steady (ket []))
  have h (μ : Fin 4) : Tendsto (fun t => vector (M t) d f μ) l (𝓝 (vector m d f μ)) := (hm.pair [(d,f.val)] [(d,partialTest f μ)]).const_mul Complex.I
  dsimp only [atFit,read,comparison]
  exact ((hm.gram (R i) (R j)).add (hm.gram (L j) (L i))).sub
    (((tendsto_finsetSum Finset.univ fun μ _ => (h μ).const_mul (sigma μ i j)).const_mul 2).const_mul 1)

theorem continuous_read (m : Word → ℂ) (c : Clause B) : Continuous (atFit m c) :=
  continuous_iff_continuousAt.mpr fun _ =>
    moving (M:=fun _ => m) (fun _ => tendsto_const_nhds) tendsto_id c

theorem continuous_law (c : Clause B) (x : Fit) :
    Continuous (fun m : Word → ℂ => atFit m c x) :=
  continuous_iff_continuousAt.mpr fun _ =>
    moving (M:=id) (fun b => (continuous_apply b).continuousAt) tendsto_const_nhds c

end ChargeLimit.OneField
