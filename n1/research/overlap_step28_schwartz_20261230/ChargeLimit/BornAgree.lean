import ChargeLimit.BornLength
import ChargeLimit.WardModels

/-! An exact length comparison of two moment functionals. The
argument uses only ordered readings at that length, even if the
two descriptions use different vacuum probability spaces. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}
variable {D E : Data} {L K : Regulators}

def AtOrder (D : Data) (M : Moment.Functional) (n : ℕ) :=
  ∀ u : Word, CompactWord u → u.length = n →
    M (fun R => product R u) = D.moment u

lemma AtOrder.compare (h : AtOrder D M n) (g : AtOrder E N n) (he : Agrees D E n)
    (ha : A ∈ homogeneous n) : M A = N A := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul z _ _ hx => rw [map_smul,map_smul,hx]
  | mem _ hu =>
    obtain ⟨u,hu,rfl,rfl⟩ := hu
    rw [h u hu rfl,g u hu rfl,he.moment u]

variable {S : Type} [MeasurableSpace S] {P : Measure S} {U : S → QuantumTheory}
open GNS

lemma raw_three (hw : ∀ s, IsWightman (U s))
    (hm : WordMean P (fun s => (sector (U s)).moment) D.moment) :
    Moment.Raw P U 3 := by
  intro u _ _
  have he (s : S) : value (U s) (fun T => product T u) = (sector (U s)).moment u :=
    (value_word (kin (hw s)) _).trans (sector_moment (hw s) _).symm
  simp only [he]
  exact (hm u).integrable

lemma at_order (hw : ∀ s, IsWightman (U s))
    (hm : WordMean P (fun s => (sector (U s)).moment) D.moment)
    (ha : Moment.Represents P U 3 M) (hn : n ≤ 3) : AtOrder D M n := by
  intro u hu hl
  rw [ha.average (word hu (hl.le.trans hn))]
  have he (s : S) : value (U s) (fun T => product T u) = (sector (U s)).moment u :=
    (value_word (kin (hw s)) _).trans (sector_moment (hw s) _).symm
  simp only [he]
  exact (hm u).mean

end ChargeLimit.Born
