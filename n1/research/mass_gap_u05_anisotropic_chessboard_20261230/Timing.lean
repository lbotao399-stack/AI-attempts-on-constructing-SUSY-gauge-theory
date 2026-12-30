import StripBound.Representatives
import StripBound.Central

/-! Choose one temporal width for the finite sum of endpoint states. Its size does not enter the field constant. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
variable {l l' : Word} {N M r : ℕ} {A : Finset Label} {h B X R κ : ℝ}
variable {tr : Trajectory} {D : Notes tr} {P : Budget D A}
variable {χ : Renormalization tr} {z₀ : MassLift.Scalar} {σ : Selection χ}
theorem match_time (a : 6 < ℓ) (e : 0 < ε) (k : ε ≤ 1) :
    ∃ (M : ℕ) (s : ℝ), 0 < M ∧ 3*ε/4 ≤ s ∧ s ≤ ε ∧ ℓ = M*(2*s) := by
  have hℓ : 0 < ℓ := by linarith
  let M := ⌈ℓ/(2*ε)⌉₊
  have m₀ : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have m : 0 < (M:ℝ) := by exact_mod_cast m₀
  have b : ℓ ≤ M * (2*ε) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have u : ((M:ℝ)-1)*(2*ε) < ℓ := by
    apply (lt_div_iff₀ (by positivity)).mp
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
  refine ⟨M,ℓ/(M*2),m₀,(le_div_iff₀ (by positivity)).mpr ?_,
    (div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · linarith
  · linarith
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem Packet.limit_time (K : Packet) :
    ∃ T : ℝ, ∀ i, Before T (K.words i) := by
  let B := ⋃ i, window (K.words i)
  have c : IsCompact B := isCompact_iUnion fun i => window_compact (K.pos i).1
  obtain ⟨t,ht⟩ := c.bddAbove_image (f := fun x => x 0) (by fun_prop)
  refine ⟨t+1,fun i p hp x hx => ?_⟩
  have e : x 0 ≤ t := ht ⟨x,Set.mem_iUnion.mpr ⟨i,window_mem hp hx⟩,rfl⟩
  linarith

theorem Before.later (z : Before t w) (h : t+δ ≤ ℓ) :
    Before ℓ (slide 0 δ w) := by
  intro p hp x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have a := z q hq _ (shiftT_supp hx)
  simp only [PiLp.sub_apply,component,ite_true] at a
  linarith

theorem EndAt.mirror (z : EndAt 0 ℓ w) (o : Ops) : EndAt (-ℓ) ℓ (bra o w) := by
  refine ⟨reflect_order z.ord _,?_,?_⟩
  · intro p hp x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
    have h := z.hi q hq _ (reflT_supp hx)
    simp only [flip_apply,ite_true] at h
    linarith
  rw [neg_add_cancel]
  exact z.lo.mirror _

theorem timing (P : Budget D A) (g : Grid D) (y : Admissible D R) (l : 4+2*D.a₀ < R)
    (e : 0 < ε) (k : ε ≤ 1) (K : Packet) :
    ∃ (ℓ s : ℝ) (M : ℕ), Scheme P R ε ℓ s M ∧
      ∀ i, EndAt 0 ℓ (slide 0 (ε-s) (K.words i)) := by
  obtain ⟨T,hT⟩ := K.limit_time
  obtain ⟨ℓ,hℓ,a⟩ := large_width g (max 6 (T+1))
  obtain ⟨M,s,m,b,d,r⟩ := match_time ((le_max_left _ _).trans_lt hℓ) e k
  refine ⟨ℓ,s,M,⟨y,l,g.pos,e,k,a,m,b,d,r⟩,fun i => ?_⟩
  have z := slide_positive (K.pos i) (sub_nonneg.mpr d)
  exact ⟨z.1,z.2,(hT i).later (by linarith [(le_max_right _ _).trans_lt hℓ])⟩

theorem localized (P : Budget D A) (e : Inputs χ z₀ D) (q : Laws σ.S G o)
    (d : Compatible G o D.θ) (y : Admissible D R) (l : 4+2*D.a₀ < R)
    (h : 0 < ε) (k : ε ≤ 1) (a : Small A R P.r ε p) (F K : Packet) :
    ‖through σ.S o F K ε p‖ ≤ rate P R ε * √(square σ.S o F) * √(square σ.S o K) := by
  obtain ⟨ℓ,s,M,c,v⟩ := timing P e.grid y l h k K
  let K' := K.delay (ε-s) (sub_nonneg.mpr c.outer)
  refine central q d (K := K) (g := a.fits h c.inner) c.outer c.pos ?_ F
  refine ⟨M,c.count,fun i j => ?_⟩
  exact c.pairs e q.pts d a (K'.pos i) (K'.pos j) ((v i).mirror o) (v j)

#print axioms StripBound.match_time
#print axioms StripBound.Packet.limit_time
#print axioms StripBound.Before.later
#print axioms StripBound.EndAt.mirror
#print axioms StripBound.timing
#print axioms StripBound.localized

end StripBound
end
