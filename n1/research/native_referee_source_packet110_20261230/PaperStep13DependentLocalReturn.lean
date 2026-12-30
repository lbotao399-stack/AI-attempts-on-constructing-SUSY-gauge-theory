import PaperStep13ScalarAssembly

/-! Dependent-state analogue of the conditional #2119 local reset
receiver. At different resolutions the actual prepared coefficient
spaces need not be embedded into one common Banach space. Every
correction is the returned coupling of the same literal step. -/
noncomputable section
open Set
namespace Paper.Step13DependentLocalReturn
open Paper.Step13TraceCore Paper.Step13ScalarAssembly
variable {k:ℕ} (R:PreparedReturn k)
    [∀ s,NormedAddCommGroup (R.State s)]
    [∀ s,NormedSpace ℂ (R.State s)]
    [∀ s,Star (R.State s)]

def slot (c:Trial k) (r:Fin (k+1)→ℝ) (s:Fin (k+1)):Set ℂ :=
  {z|‖z-c s‖<3*r s}

def localCorrection (m:ℕ→ℂ) (j:Fin k) (z:ℂ) (a:R.State j.succ):ℂ :=
  z+m j.val-(R.step j z a).1

/-- One stage's actual state and its scalar return, with analytic path
tests only on admitted complete local coefficient inputs. There is no
whole-tail correction, no fitted solution and no common state space. -/
structure LocalSource (c:Trial k) (r:Fin (k+1)→ℝ) (m:ℕ→ℂ) (d:ℕ→ℝ) where
  room : (s:Fin (k+1))→Set (R.State s)
  realCenter : Paper.Step13ConjugateFit.conjugate c=c
  roomReal : ∀ s, MapsTo star (room s) (room s)
  startRoom : MapsTo R.startup (slot c r (Fin.last k)) (room (Fin.last k))
  startHol : DifferentiableOn ℂ R.startup (slot c r (Fin.last k))
  startReal : ∀ z∈slot c r (Fin.last k),R.startup (star z)=star (R.startup z)
  stepRoom : ∀ (j:Fin k) (z:ℂ) (a:R.State j.succ),z∈slot c r j.succ→a∈room j.succ→
    (R.step j z a).2.2∈room j.castSucc
  stepReal : ∀ (j:Fin k) (z:ℂ) (a:R.State j.succ),z∈slot c r j.succ→a∈room j.succ→
    (R.step j (star z) (star a)).2.2=star ((R.step j z a).2.2)
  stepCurve : ∀ j {U:Set ℂ},IsOpen U→∀ {z:ℂ→ℂ} {a:ℂ→R.State j.succ},
    DifferentiableOn ℂ z U→DifferentiableOn ℂ a U→
    MapsTo z U (slot c r j.succ)→MapsTo a U (room j.succ)→
    DifferentiableOn ℂ (fun t=>(R.step j (z t) (a t)).2.2) U
  readBound : ∀ (j:Fin k) (z:ℂ) (a:R.State j.succ),z∈slot c r j.succ→a∈room j.succ→
    ‖localCorrection R m j z a‖≤d j.val
  readReal : ∀ (j:Fin k) (z:ℂ) (a:R.State j.succ),z∈slot c r j.succ→a∈room j.succ→
    localCorrection R m j (star z) (star a)=star (localCorrection R m j z a)
  readCurve : ∀ j {U:Set ℂ},IsOpen U→∀ {z:ℂ→ℂ} {a:ℂ→R.State j.succ},
    DifferentiableOn ℂ z U→DifferentiableOn ℂ a U→
    MapsTo z U (slot c r j.succ)→MapsTo a U (room j.succ)→
    DifferentiableOn ℂ (fun t=>localCorrection R m j (z t) (a t)) U

variable {R} {c:Trial k} {r:Fin (k+1)→ℝ} {m:ℕ→ℂ} {d:ℕ→ℝ}

theorem slot_real (S:LocalSource R c r m d) (s:Fin (k+1)):
    MapsTo star (slot c r s) (slot c r s):=by
  intro z hz
  have he:star (c s)=c s:=congrFun S.realCenter s
  change ‖star z-c s‖<3*r s
  rw [←he,←star_sub,norm_star]
  exact hz

/-- One actual reverse walk: only slots from s through k enter. The
reflected state is the very same actual walk, not an analytic
extension independently assigned to a conjugate trial. -/
theorem state_tracks (S:LocalSource R c r m d) {U:Set ℂ} (ho:IsOpen U)
    {v:ℂ→Trial k} (s:Fin (k+1))
    (hslots:∀ t:Fin (k+1),s.val≤t.val→MapsTo (fun z=>v z t) U (slot c r t))
    (hhol:∀ t:Fin (k+1),s.val≤t.val→DifferentiableOn ℂ (fun z=>v z t) U):
    MapsTo (fun z=>arrays R (v z) s) U (S.room s) ∧
    DifferentiableOn ℂ (fun z=>arrays R (v z) s) U ∧
    (∀ z∈U, arrays R (Paper.Step13ConjugateFit.conjugate (v z)) s=star (arrays R (v z) s)):=by
  induction s using Fin.reverseInduction with
  | last =>
    refine ⟨?_,?_,?_⟩
    · intro z hz
      change arrays R (v z) (Fin.last k)∈S.room (Fin.last k)
      rw [arrays_last]
      exact S.startRoom (hslots _ le_rfl hz)
    · have he : (fun z=>arrays R (v z) (Fin.last k)) = R.startup ∘ (fun z=>v z (Fin.last k)) := by
        funext z; simp
      rw [he]
      exact S.startHol.comp (hhol _ le_rfl) (hslots _ le_rfl)
    · intro z hz
      simpa only [arrays_last,Paper.Step13ConjugateFit.conjugate] using S.startReal _ (hslots _ le_rfl hz)
  | cast i ih =>
    have hi : i.castSucc.val ≤ i.succ.val:=Nat.le_succ _
    obtain ⟨ha,hh,hr⟩:=ih (fun t ht=>hslots t (hi.trans ht)) (fun t ht=>hhol t (hi.trans ht))
    refine ⟨?_,?_,?_⟩
    · intro z hz
      change arrays R (v z) i.castSucc∈S.room i.castSucc
      rw [arrays_step]
      exact S.stepRoom i _ _ (hslots i.succ hi hz) (ha hz)
    · simpa only [arrays_step] using S.stepCurve i ho (hhol i.succ hi) hh (hslots i.succ hi) ha
    · intro z hz
      rw [arrays_step,arrays_step,hr z hz]
      exact S.stepReal i _ _ (hslots i.succ hi hz) (ha hz)

/-- The actual discrepancy has the entire finer-tail bound, reality,
and holomorphic line/curve test, derived rather than assumed. -/
theorem correction_tracks (S:LocalSource R c r m d) (j:Fin k)
    {U:Set ℂ} (ho:IsOpen U) {v:ℂ→Trial k}
    (hv:MapsTo v U (tailBox j.val c r))
    (hh:∀ s:Fin (k+1),j.val<s.val→DifferentiableOn ℂ (fun t=>v t s) U):
    (∀ t∈U,‖discrepancy R m (v t) j.val‖≤d j.val) ∧
    DifferentiableOn ℂ (fun t=>discrepancy R m (v t) j.val) U ∧
    (∀ t∈U,discrepancy R m (Paper.Step13ConjugateFit.conjugate (v t)) j.val=
      star (discrepancy R m (v t) j.val)):=by
  have hs:∀ s:Fin (k+1),j.succ.val≤s.val→MapsTo (fun z=>v z s) U (slot c r s):=by
    intro s h t ht
    exact hv ht s ((Nat.lt_succ_self j.val).trans_le h)
  obtain ⟨ha,hh',hr⟩:=state_tracks S ho j.succ hs (fun s h=>hh s ((Nat.lt_succ_self j.val).trans_le h))
  refine ⟨?_,?_,?_⟩
  · intro t ht
    simpa only [discrepancy,dif_pos j.isLt,localCorrection] using
      S.readBound j _ _ (hs j.succ le_rfl ht) (ha ht)
  · simpa only [discrepancy,dif_pos j.isLt,localCorrection] using
      S.readCurve j ho (hh j.succ (Nat.lt_succ_self _)) hh' (hs j.succ le_rfl) ha
  · intro t ht
    simpa only [discrepancy,dif_pos j.isLt,localCorrection,Paper.Step13ConjugateFit.conjugate,hr t ht] using
      S.readReal j _ _ (hs j.succ le_rfl ht) (ha ht)

theorem correction_point (S:LocalSource R c r m d) (j:Fin k) (b:Trial k)
    (hb:b∈tailBox j.val c r):
    ‖discrepancy R m b j.val‖≤d j.val ∧
      discrepancy R m (Paper.Step13ConjugateFit.conjugate b) j.val=star (discrepancy R m b j.val):=by
  have h:=correction_tracks S j isOpen_univ (v:=fun _=>b) (fun _ _=>hb)
    (fun s _=>differentiableOn_const (b s))
  exact ⟨h.1 0 (mem_univ _),h.2.2 0 (mem_univ _)⟩

end Paper.Step13DependentLocalReturn
#print axioms Paper.Step13DependentLocalReturn.state_tracks
#print axioms Paper.Step13DependentLocalReturn.correction_tracks
#print axioms Paper.Step13DependentLocalReturn.correction_point
