import LocalTrace

/-! # Interior and strip contributions to the local Wilson trace

The two cuts on the gluino lattice are between N−1 and 0 and between
⌊N/2⌋−1 and ⌊N/2⌋. For even N these are the two reflection planes through
the shared sites of the doubled gauge lattice. The bounds below also apply
to odd N and to overlapping strips. They concern support and counting.
-/
namespace Paper.Reflection
open YM.CF YM.CF.Lat
open YM.Lattice (separation separation_comm separation_self component_le)
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- Contribution of the twelve components at x, including the constant
part of the local log weight. -/
def traceSite (cut : Lattice N) (u : ℝ) (k : ℕ) (U : GaugeField (N*2)) (x : Lattice N) : ℝ :=
  u/4 * (∑ a : Fin 4 × Fin 3,
    (localTraceMatrix (hermitianWilson cut (fermionLinks U)) k (x,a) (x,a)).re) -
    6 * Real.log 2

def traceSum (cut : Lattice N) (u : ℝ) (k : ℕ) (U : GaugeField (N*2))
    (S : Finset (Lattice N)) : ℝ := ∑ x ∈ S, traceSite cut u k U x

theorem traceSite_local (cut : Lattice N) (u : ℝ) (k : ℕ) (x : Lattice N)
    {U V : GaugeField (N*2)}
    (h : YM.Lattice.Agrees (within x (2+k*2)) (fermionLinks U) (fermionLinks V)) :
    traceSite cut u k U x = traceSite cut u k V x := by
  unfold traceSite
  refine congrArg₂ (· - ·) (congrArg₂ (· * ·) rfl ?_) rfl
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg Complex.re ((trace_locality cut k).localU (x,a) (x,a) (fermionLinks U) (fermionLinks V) h)

theorem traceSum_univ (cut : Lattice N) (u : ℝ) (k : ℕ) (U : GaugeField (N*2)) :
    traceSum cut u k U Finset.univ =
      u/4 * (Matrix.trace (localTraceMatrix (hermitianWilson cut (fermionLinks U)) k)).re -
        6 * (N.val:ℝ)^4 * Real.log 2 := by
  have hc : Fintype.card (Lattice N) = N.val^4 := YM.Lattice.site_card N
  simp only [traceSum,traceSite,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,hc,Matrix.trace,Matrix.diag_apply,Component,
    Fintype.sum_prod_type,Complex.re_sum]
  push_cast
  ring

/-- Shrink the half-open coordinate interval [lo,hi) by r on each end. -/
def traceInterior (N : ℕ+) (a : Fin 4) (r lo hi : ℕ) : Finset (Lattice N) :=
  Finset.univ.filter fun x => lo+r ≤ (x a).val ∧ (x a).val+r < hi

def traceStrip (N : ℕ+) (a : Fin 4) (r : ℕ) : Finset (Lattice N) :=
  Finset.univ \ (traceInterior N a r 0 (N.val/2) ∪ traceInterior N a r (N.val/2) N.val)

@[simp] theorem mem_traceInterior {x : Lattice N} {a : Fin 4} {r lo hi : ℕ} :
    x ∈ traceInterior N a r lo hi ↔ lo+r ≤ (x a).val ∧ (x a).val+r < hi := by
  simp [traceInterior]

theorem mem_traceStrip {x : Lattice N} {a : Fin 4} {r : ℕ} :
    x ∈ traceStrip N a r ↔ x ∉ traceInterior N a r 0 (N.val/2) ∧
      x ∉ traceInterior N a r (N.val/2) N.val := by
  simp only [traceStrip,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,not_or]

/-- The actual torus metric controls a coordinate without wraparound
if the center is sufficiently far from the seam. -/
theorem traceInterior_ball {x y : Lattice N} {a : Fin 4} {r t lo hi : ℕ}
    (he : hi ≤ N.val) (hx : x ∈ traceInterior N a (r+t) lo hi)
    (hy : y ∈ within x r) : y ∈ traceInterior N a t lo hi := by
  rw [mem_traceInterior] at hx ⊢
  have h (p q : Lattice N) (hs : separation p q ≤ r) (hqp : (q a).val ≤ (p a).val) :
      min ((p a).val - (q a).val) (N.val - ((p a).val - (q a).val)) ≤ r := by
    have g := (component_le (p-q) a).trans hs
    rw [YM.Lattice.lift,Pi.sub_apply,ZMod.valMinAbs_natAbs_eq_min,ZMod.val_sub hqp] at g
    exact g
  have hN := ZMod.val_lt (y a)
  rcases le_total (y a).val (x a).val with hle | hle
  · have q := h x y hy hle
    omega
  · have q := h y x (by rw [separation_comm]; exact hy) hle
    omega

theorem traceStrip_ball {x y : Lattice N} {a : Fin 4} {r : ℕ}
    (hx : x ∈ traceStrip N a r) (hy : y ∈ within x r) :
    y ∈ traceStrip N a (r+r) := by
  rw [mem_traceStrip] at hx ⊢
  have h : x ∈ within y r := by
    change separation y x ≤ r
    rw [separation_comm]
    exact hy
  exact ⟨fun q => hx.1 (traceInterior_ball (Nat.div_le_self _ _) q h),
    fun q => hx.2 (traceInterior_ball le_rfl q h)⟩

theorem traceInterior_local (cut : Lattice N) (u : ℝ) (k : ℕ) (a : Fin 4) (lo hi : ℕ)
    (he : hi ≤ N.val) {U V : GaugeField (N*2)}
    (h : YM.Lattice.Agrees (traceInterior N a 0 lo hi : Set (Lattice N))
      (fermionLinks U) (fermionLinks V)) :
    traceSum cut u k U (traceInterior N a (2+k*2) lo hi) =
      traceSum cut u k V (traceInterior N a (2+k*2) lo hi) := by
  refine Finset.sum_congr rfl fun x hx => traceSite_local cut u k x ?_
  intro e h₁ h₂
  exact h e (traceInterior_ball (t:=0) he hx h₁) (traceInterior_ball (t:=0) he hx h₂)

theorem traceStrip_local (cut : Lattice N) (u : ℝ) (k : ℕ) (a : Fin 4)
    {U V : GaugeField (N*2)}
    (h : YM.Lattice.Agrees (traceStrip N a ((2+k*2)+(2+k*2)) : Set (Lattice N))
      (fermionLinks U) (fermionLinks V)) :
    traceSum cut u k U (traceStrip N a (2+k*2)) =
      traceSum cut u k V (traceStrip N a (2+k*2)) := by
  refine Finset.sum_congr rfl fun x hx => traceSite_local cut u k x ?_
  exact fun e h₁ h₂ => h e (traceStrip_ball hx h₁) (traceStrip_ball hx h₂)

theorem trace_split (cut : Lattice N) (u : ℝ) (k : ℕ) (U : GaugeField (N*2)) (a : Fin 4) :
    let r := 2+k*2
    u/4 * (Matrix.trace (localTraceMatrix (hermitianWilson cut (fermionLinks U)) k)).re -
      6 * (N.val:ℝ)^4 * Real.log 2 =
    traceSum cut u k U (traceInterior N a r 0 (N.val/2)) +
    traceSum cut u k U (traceInterior N a r (N.val/2) N.val) +
    traceSum cut u k U (traceStrip N a r) := by
  intro r
  have hd : Disjoint (traceInterior N a r 0 (N.val/2))
      (traceInterior N a r (N.val/2) N.val) := by
    refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
    rw [mem_traceInterior] at h₁ h₂
    omega
  rw [← traceSum_univ]
  unfold traceSum traceStrip
  rw [← Finset.sum_union hd]
  symm
  rw [add_comm,Finset.sum_sdiff (Finset.subset_univ _)]

/-- Two planes, with at most r layers on either side of each plane. -/
theorem traceStrip_card (N : ℕ+) (a : Fin 4) (r : ℕ) :
    (traceStrip N a r).card ≤ 4*r*N.val^3 := by
  let M := N.val/2
  let T := Finset.range r ∪ Finset.Ico (M-r) (M+r) ∪ Finset.Ico (N.val-r) N.val
  have ht : T.card ≤ 4*r := by
    refine (Finset.card_union_le _ _).trans ?_
    have h := Finset.card_union_le (Finset.range r) (Finset.Ico (M-r) (M+r))
    rw [Finset.card_range,Nat.card_Ico] at h
    rw [Nat.card_Ico]
    omega
  let f := fun x : Lattice N => ((x a).val,fun j : Fin 3 => x (a.succAbove j))
  have hi : Function.Injective f := by
    intro x y he
    funext i
    by_cases h : i = a
    · subst i
      exact ZMod.val_injective _ (congrArg Prod.fst he)
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    exact congrFun (congrArg Prod.snd he) j
  calc
    _ ≤ (T ×ˢ (Finset.univ : Finset (Fin 3 → ZMod N.val))).card := by
      refine Finset.card_le_card_of_injOn f ?_ hi.injOn
      intro x hx
      rw [Finset.mem_coe,mem_traceStrip,mem_traceInterior,mem_traceInterior] at hx
      simp only [Finset.mem_coe,f,Finset.mem_product,Finset.mem_univ,and_true,T,
        Finset.mem_union,Finset.mem_range,Finset.mem_Ico,M]
      have hN := ZMod.val_lt (x a)
      omega
    _ ≤ _ := by
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      exact Nat.mul_le_mul_right _ ht

/-- The shrunken contribution only reads fine links starting strictly
between the two bounding planes. This includes the second hop. -/
theorem traceInterior_fine (cut : Lattice N) (u : ℝ) (k : ℕ) (a : Fin 4) (lo hi : ℕ)
    (he : hi ≤ N.val) (hp : 0 < lo ∨ hi < N.val)
    {U V : GaugeField (N*2)}
    (h : ∀ (y : Lattice (N*2)) (i : Fin 4), 2*lo < (y a).val →
      (y a).val < 2*hi → U (y,i) = V (y,i)) :
    traceSum cut u k U (traceInterior N a (2+k*2) lo hi) =
      traceSum cut u k V (traceInterior N a (2+k*2) lo hi) := by
  refine traceInterior_local cut u k a lo hi he ?_
  rintro ⟨x,i⟩ hx hy
  change x ∈ traceInterior N a 0 lo hi at hx
  change x + unitStep i ∈ traceInterior N a 0 lo hi at hy
  rw [mem_traceInterior] at hx hy
  have hn := ZMod.val_lt (x a)
  have hf : (fineSite x a).val = 2*(x a).val+1 := by
    apply ZMod.val_natCast_of_lt
    change 2*(x a).val+1 < N.val*2
    omega
  have hm : 2*lo < ((fineSite x + unitStep i : Lattice (N*2)) a).val ∧
      ((fineSite x + unitStep i : Lattice (N*2)) a).val < 2*hi := by
    by_cases ha : a = i
    · subst i
      simp only [unitStep,Pi.add_apply,Pi.single_eq_same] at hy ⊢
      have hw : (x a + 1).val = ((x a).val+1) % N.val := by
        rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
      have he' : (x a).val+1 < N.val := by
        by_contra hb
        rw [show (x a).val+1 = N.val by omega,Nat.mod_self] at hw
        omega
      rw [Nat.mod_eq_of_lt he'] at hw
      have hg : (fineSite x a + 1).val = (fineSite x a).val+1 := by
        have hh : (fineSite x a).val + 1 < (N*2 : ℕ+).val := by
          change (fineSite x a).val+1 < N.val*2
          omega
        have hh' := ZMod.val_natCast_of_lt hh
        rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at hh'
        exact hh'
      omega
    · simp only [unitStep,Pi.add_apply,Pi.single_apply,if_neg ha,add_zero]
      omega
  exact congrArg₂ (· * ·) (h (fineSite x) i (by omega) (by omega))
    (h (fineSite x + unitStep i) i hm.1 hm.2)

/-- Retaining the strip in the measure cancels just that part of the
local subtraction. The remaining two factors are functions of one half
each. This identity does not assume or imply reflection positivity. -/
theorem traceStrip_factor (cut : Lattice N) (u : ℝ) (k : ℕ) (U : GaugeField (N*2))
    (a : Fin 4) (L : ℝ) :
    let r := 2+k*2
    Real.exp (traceSum cut u k U (traceStrip N a r)) *
      Real.exp (L - (u/4 * (Matrix.trace
        (localTraceMatrix (hermitianWilson cut (fermionLinks U)) k)).re -
        6 * (N.val:ℝ)^4 * Real.log 2)) =
    Real.exp (-traceSum cut u k U (traceInterior N a r 0 (N.val/2))) *
    Real.exp (-traceSum cut u k U (traceInterior N a r (N.val/2) N.val)) *
    Real.exp L := by
  intro r
  rw [trace_split cut u k U a,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply congrArg Real.exp
  ring

/-- Absolute cost of the strip in the actual local action. -/
theorem traceStrip_abs (cut : Lattice N) (u : ℝ) (k : ℕ) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) (a : Fin 4) (r : ℕ) :
    |traceSum cut u k U (traceStrip N a r)| ≤
      4*r*(N.val:ℝ)^3 * (3 * |u| * (16+8192*rho^k) + 6 * Real.log 2) := by
  let A := hermitianWilson cut (fermionLinks U)
  let B := localTraceMatrix A k
  have hA : ‖A‖ ≤ 16 := by
    have hs := band adjointHom (fermionLinks U) cut (plaq_regular _ h)
    rw [hermitian_is] at hs
    exact hs.bound
  have hg : ‖cfc (fun t : ℝ => |t|) A‖ ≤ 16 := by
    apply norm_cfc_le (by norm_num)
    intro t ht
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem ht).trans hA
  have hB : ‖B‖ ≤ 16+8192*rho^k := by
    refine (norm_le_norm_add_norm_sub (cfc (fun t : ℝ => |t|) A) B).trans ?_
    exact add_le_add hg (local_trace_error cut _ h k)
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsite (x : Lattice N) :
      |traceSite cut u k U x| ≤ 3 * |u| * (16+8192*rho^k) + 6 * Real.log 2 := by
    have ht : |∑ i : Fin 4 × Fin 3, (B (x,i) (x,i)).re| ≤ 12*(16+8192*rho^k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin 4 × Fin 3, (16+8192*rho^k) :=
          Finset.sum_le_sum fun i _ =>
            (Complex.abs_re_le_norm _).trans ((norm_entry B (x,i) (x,i)).trans hB)
        _ = _ := by simp [nsmul_eq_mul]; ring
    unfold traceSite
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 6 * Real.log 2 by positivity)]
    refine add_le_add ?_ le_rfl
    refine (mul_le_mul_of_nonneg_left ht (abs_nonneg (u/4))).trans_eq ?_
    rw [abs_div,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    ring
  unfold traceSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => hsite x).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hp := rho_pos
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast traceStrip_card N a r) (by positivity)

end
end Paper.Reflection
#print axioms Paper.Reflection.trace_split
#print axioms Paper.Reflection.traceStrip_card
#print axioms Paper.Reflection.traceStrip_local
#print axioms Paper.Reflection.traceInterior_fine
#print axioms Paper.Reflection.traceStrip_abs
#print axioms Paper.Reflection.traceStrip_factor
