import ChargeLimit.AnchorSignal

/-! The numerical signal excludes every nonzero direction in the homogeneous system, including a pure change of transformation coefficient. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily} {m m' : Word → ℂ}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

def Hom (m : Word → ℂ) (x : Fit) := ∀ i : Fin 3,
  atFit m (p.probe i) x = atFit m (p.probe i) 0

lemma hom_congr (h : Screen.Coincide m m') : p.Hom m x ↔ p.Hom m' x := by
  simp only [Hom,atFit,read_congr h]

lemma kernel (hs : p.Signal (vacuumNumber (kinBase W))) (hx : p.Hom (vacuumNumber (kinBase W)) x) :
    x = 0 := by
  obtain ⟨⟨ht,hb⟩,_,hn⟩ := (p.signal_iff W).mp hs
  have hd := hx 0
  have ha := hx 1
  have he := hx 2
  have hd₀ : (p.frame (kinBase W)).div 0 = 0 := by simp [Frame.div]
  have ha₀ : (p.frame (kinBase W)).changeAt 0 = 0 := by simp [Frame.changeAt,Frame.act]
  rw [p.divergence W,p.divergence W,hd₀,norm_zero,zero_pow (by decide : 2 ≠ 0),
    Complex.ofReal_zero,Complex.ofReal_eq_zero,sq_eq_zero_iff,norm_eq_zero] at hd
  rw [p.variation W,p.variation W,ha₀,norm_zero,zero_pow (by decide : 2 ≠ 0),
    Complex.ofReal_zero,Complex.ofReal_eq_zero,sq_eq_zero_iff,norm_eq_zero] at ha
  rw [p.diagonal,p.diagonal,sub_left_inj,p.zero_energy,Complex.ofReal_zero,Complex.ofReal_eq_zero,
    p.scaled_energy _ ht hd] at he
  have hz : x 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_right hn))
  have hy : x 1 = 0 := by rw [p.parallel _ ht hd,hz,zero_mul]
  rw [Frame.changeAt,Frame.act,hz,hy,zero_smul,zero_smul,zero_add,zero_sub,neg_eq_zero] at ha
  have hw := (smul_eq_zero.mp ha).resolve_right hb
  exact funext fun i => by fin_cases i; exact hz; exact hy; exact hw

theorem no_escape (hl : LocalMoments m) (hs : p.Signal (Screen.clip m))
    (hx : p.Hom (Screen.clip m) x) : x = 0 := by
  have hv := (p.signal_congr (Screen.clip_eq _)).mp hs
  have hu := (p.hom_congr (Screen.clip_eq _)).mp hx
  obtain ⟨T,W,_,hm⟩ := model hl
  rw [← hm] at hv hu
  exact p.kernel W hv hu

end Port

end ChargeLimit.Stability
