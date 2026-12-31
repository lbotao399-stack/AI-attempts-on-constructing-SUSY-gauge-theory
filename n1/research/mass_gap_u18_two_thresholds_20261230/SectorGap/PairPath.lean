import SectorGap.Response
import SectorGap.PriceFloor
import LatticeDag.Xi

/-!
# One cofinal pair of maps for both lattices

The same ratio that measures the periodic two-point response controls
the compensated U17 test. The two profile masses on the unit torus are
the actual physical integrals divided by the physical four-volume.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag MeasureTheory Filter
open scoped Topology
namespace SectorGap

variable {P : Programme} {X : Auxiliary P} {s : Selection P.R} {V : Label} {δ t : ℝ}

/-- An alternative, undivided finite supplier for the same pair input. -/
theorem twisted_of_price (w : ℕ → ℕ → ℝ) {C : ℝ} (hc : 0 < C)
    (hi : Prices.Insert boxes (fun j => partition X j.1 j.2) (fun j => inserted X j.1 j.2)
      (fun j => w j.1 j.2) C) : LatticeDag.Xi.TwistedPair X := by
  obtain ⟨b,hb,h⟩ := hi
  refine ⟨b/C,div_pos hb hc,?_⟩
  exact mem_curry_iff.mp (Prices.raw hc hb h)

structure PairPath where
  q : ℕ → ℕ
  e : ℕ → ℕ
  hq : StrictMono q
  he : StrictMono e
  u : ℝ
  v : ℝ
  hu : 0 < u
  hv : 0 < v

namespace PairPath

variable (p : PairPath)

def along (s : Selection P.R) (a : ℕ → ℕ → ℝ) (j : ℕ × ℕ) : ℝ :=
  a (s.p (p.q j.1)) (s.c (p.e j.2))

theorem cofinal (s : Selection P.R) {Y : ℕ → ℕ → Prop}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Y i N) :
    ∀ᶠ j in boxes, Y (s.p (p.q j.1)) (s.c (p.e j.2)) := by
  refine mem_curry_iff.mpr ?_
  filter_upwards [(s.hp.comp p.hq).tendsto_atTop.eventually h] with i hi
  exact (s.hc.comp p.he).tendsto_atTop.eventually hi

def Reads (X : Auxiliary P) (s : Selection P.R) (V : Label) (δ t : ℝ) : Prop :=
  (∫ x, X.f x) = (p.u:ℂ) ∧ (∫ x, X.g x) = (p.v:ℂ) ∧ 0 < δ ∧ δ ≤ t ∧
  (∀ᶠ j in boxes, 0 < p.along s (partition X) j ∧
    (δ/2) * (p.u*p.v) * p.along s (partition X) j ≤ p.along s (inserted X) j) ∧
  Tendsto (fun j => p.along s (inserted X) j / p.along s (partition X) j)
    boxes (𝓝 (t*p.u*p.v)) ∧
  (∀ f g : Test, TimeOrdered ![f,g] →
    IterLim (fun i N => corrA P.R (s.p (p.q i)) (s.c (p.e N)) [(V,f),(V,g)])
      ((t:ℂ) * (∫ x, f x) * ∫ x, g x)) ∧
  (∀ f g : Test, SepP X.d [f,g] →
    IterLim (fun i N => X.pair (s.p (p.q i)) (s.c (p.e N)) f g)
      ((t:ℂ) * (∫ x, f x) * ∫ x, g x))

theorem path (h : Response X s V δ t) : ∃ p : PairPath, p.Reads X s V δ t := by
  obtain ⟨hd,lo,u,v,hu,hv,a,b,_,q,e,hq,he,lim,ord,sep⟩ := h
  let k : PairPath := ⟨q,e,hq,he,u,v,hu,hv⟩
  refine ⟨k,a,b,hd,lo,?_,lim,ord,sep⟩
  have d : (δ/2)*(u*v) < t*u*v := by
    rw [mul_assoc t]
    exact mul_lt_mul_of_pos_right ((half_lt_self hd).trans_le lo) (mul_pos hu hv)
  filter_upwards [lim.eventually (lt_mem_nhds d)] with j hj
  have g := magnetic X (s.p (q j.1)) (s.c (e j.2))
  exact ⟨g,(le_div_iff₀ g).mp (le_of_lt hj)⟩

theorem prices (h : p.Reads X s V δ t) (w : ℕ → ℕ → ℝ) (C : ℝ) :
    Prices.Vacuum boxes (p.along s (partition X)) (p.along s w) C ↔
      Prices.Insert boxes (p.along s (partition X)) (p.along s (inserted X)) (p.along s w) C := by
  obtain ⟨_,_,hd,_,fin,lim,_⟩ := h
  exact Prices.equivalent (mul_pos (half_pos hd) (mul_pos p.hu p.hv)) (fin.mono fun _ e => e.2) lim

theorem matches_volume {d : ℝ} (hd : 0 < d) :
    d^8 * (p.u/d^4) * (p.v/d^4) = p.u*p.v := by
  field_simp
  <;> ring

end PairPath
end SectorGap

#print axioms SectorGap.twisted_of_price
#print axioms SectorGap.PairPath.path
#print axioms SectorGap.PairPath.prices
#print axioms SectorGap.PairPath.matches_volume
