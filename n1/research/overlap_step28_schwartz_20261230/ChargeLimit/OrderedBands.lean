import ChargeLimit.ReflectionForm
import ChargeLimit.EuclideanPair

/-! Pairwise support separation throughout adjoint reversal.
The first word is consumed from the reflection plane outwards. -/
noncomputable section
open Paper
namespace ChargeLimit.Reflection
open Physical Ordered Tubes

def After (f g : Test) := ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, y 3 < x 3

structure Bands (w : Word) : Prop where
  compact : CompactWord w
  strict : w.Pairwise (fun e d => After e.2 d.2)

def Apart (u v : Word) := ∀ e ∈ u, ∀ d ∈ v, After (reflect e.2) d.2

variable {u v : Word} {l : Paper.Field} {f g : Test}

lemma Past.bands (hp : Past v) : Bands v :=
  ⟨hp.compact,List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    hp.ordered ⟨i,hi⟩ ⟨j,hj⟩ hij⟩

lemma Past.neg (hp : Past v) {e : Paper.Field × Test} (he : e ∈ v) :
    ∀ x ∈ tsupport e.2, x 3 < 0 := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
  exact hp.negative i

lemma Past.apart (hu : Past u) (hv : Past v) : Apart u v := by
  intro e he d hd x hx y hy
  have ht := hu.neg he _ (reflect_support hx)
  rw [theta_time] at ht
  exact (hv.neg hd _ hy).trans (neg_neg_iff_pos.mp ht)

lemma After.reflected (h : After f g) : After (reflect g) (reflect f) := by
  intro x hx y hy
  have he := h _ (reflect_support hy) _ (reflect_support hx)
  rwa [theta_time,theta_time,neg_lt_neg_iff] at he

lemma Bands.ordered (hb : Bands u) :
    TimeOrdered (packetTest (fun i => (u.get i).2)) := by
  refine ⟨packet_compact fun i => hb.compact _ (List.get_mem u i),?_⟩
  intro x hx i j hij
  have h := List.pairwise_iff_getElem.mp hb.strict i.val j.val i.isLt j.isLt hij
  exact h _ (packet_support hx i) _ (packet_support hx j)

lemma Bands.tail (h : Bands ((l,f)::u)) : Bands u :=
  ⟨compact_tail h.compact,(List.pairwise_cons.mp h.strict).2⟩

lemma Bands.prepend (h : Bands v) (ha : Apart ((l,f)::u) v) (hf : HasCompactSupport (⇑f))
    (j : Paper.Field) : Bands ((j,reflect f)::v) := by
  constructor
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact reflect_compact hf
    exact h.compact b hm
  exact List.pairwise_cons.mpr ⟨fun d hd => ha (l,f) List.mem_cons_self d hd,h.strict⟩

lemma Apart.next (h : Apart ((l,f)::u) v) (hb : Bands ((l,f)::u))
    (j : Paper.Field) : Apart u ((j,reflect f)::v) := by
  intro e he d hd
  rcases List.mem_cons.mp hd with rfl|hm
  · exact After.reflected ((List.pairwise_cons.mp hb.strict).1 e he)
  exact h e (List.mem_cons_of_mem _ he) d hm

end ChargeLimit.Reflection
