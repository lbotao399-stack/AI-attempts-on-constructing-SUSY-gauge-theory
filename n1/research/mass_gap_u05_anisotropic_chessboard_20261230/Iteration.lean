import StripBound.Insertion

/-! Alternate a field and its adjoint. Only the one-step adjoint identity is needed. -/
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
def nextMark (θ : Fin 4 → Label → Label) (p : Mark) : ℕ → Mark
  | 0 => p
  | n+1 => reflM θ 0 (nextMark θ p n)

def chain (θ : Fin 4 → Label → Label) (s : ℝ) (p : Mark) : ℕ → Word → Word
  | 0, w => w
  | n+1, w => advance s (nextMark θ p n) (chain θ s p n w)

theorem Fits.next (g : Fits s p) (θ : Fin 4 → Label → Label) (n : ℕ) :
    Fits s (nextMark θ p n) := by
  induction n with
  | zero => exact g
  | succ n ih => exact ih.flip _

theorem positive_chain (h : Positive w) (g : Fits s p) (θ : Fin 4 → Label → Label) (n : ℕ) :
    Positive (chain θ s p n w) := by
  induction n with
  | zero => exact h
  | succ n ih => exact advance_positive (g.next θ n) ih

def stage (θ : Fin 4 → Label → Label) (g : Fits s p) (K : Packet) (n : ℕ) : Packet :=
  ⟨K.n,K.weight,fun i => chain θ s p n (K.words i),
    fun i => positive_chain (K.pos i) g θ n⟩

theorem step_stage (θ : Fin 4 → Label → Label) (g : Fits s p) (K : Packet) (n : ℕ) :
    stage θ g K (n+1) = (stage θ g K n).act (g.next θ n) := rfl

theorem chain_log (q : Laws S G o) (c : Compatible G o θ) (g : Fits s p) (K : Packet) :
    LogBound (fun n => square S o (stage θ g K n)) := by
  refine ⟨fun n => square_pos q _,fun n => ?_⟩
  have e : bracket S o (stage θ g K (n+1)) (stage θ g K (n+1)) =
      bracket S o (stage θ g K n) (stage θ g K (n+2)) :=
    adjoint_act q c (stage θ g K n) (stage θ g K (n+1)) (g.next θ n)
  change square S o (stage θ g K (n+1)) ^ 2 ≤ _
  rw [square_eq q,e]
  exact schwarz q _ _

def StageGrowth (S : Schwinger) (o : Ops) (θ : Fin 4 → Label → Label)
    (_g : Fits s p) (K : Packet) (X : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ i j, Dominated (fun b => (X^2)^(b*M)) fun b =>
    pairing S o (chain θ s p (b*M) (K.words i)) (chain θ s p (b*M) (K.words j))

theorem stage_bound (q : Laws S G o) (c : Compatible G o θ) {g : Fits s p}
    {X : ℝ} (hx : 0 < X) (h : StageGrowth S o θ g K X) :
    square S o (K.act g) ≤ square S o K * X^2 := by
  obtain ⟨M,hm,a⟩ := h
  have d : Dominated (fun b => (X^2)^(b*M)) (fun b =>
      bracket S o (stage θ g K (b*M)) (stage θ g K (b*M))) :=
    Dominated.combo K.weight (fun i j b =>
      pairing S o (chain θ s p (b*M) (K.words i)) (chain θ s p (b*M) (K.words j))) a
  obtain ⟨C,_,e⟩ := d
  exact (chain_log q c g K).first hm (pow_pos hx 2)
    (C := C) (fun b => by rw [square_eq q];exact e b)

#print axioms StripBound.nextMark
#print axioms StripBound.chain
#print axioms StripBound.Fits.next
#print axioms StripBound.positive_chain
#print axioms StripBound.stage
#print axioms StripBound.step_stage
#print axioms StripBound.chain_log
#print axioms StripBound.StageGrowth
#print axioms StripBound.stage_bound

end StripBound
end
