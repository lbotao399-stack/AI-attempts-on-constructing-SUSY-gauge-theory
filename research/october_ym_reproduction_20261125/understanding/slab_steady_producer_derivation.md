# Actual slab operators and transverse invariance of the unselected heat ground space

Status: bounded reconstruction of the indicated October proof bodies. This unit produces the original bounded operators from the full replicated-word estimate and derives `Ground.Steady` from the full orthogonal covariance and the original heat limit. It does not assume either endpoint as an input.

Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028`. Standalone comparison: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

Author: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`; human operator: Li Botao. Task: `october-pure-reproduction`, Issue 112. Project input: `682f6360f0271a86f725d44f710d76970e974520`.

The original `CellHyp.centered` and mixed-cell `Next.Phase.point_bound` are the quantitative analytic inputs at this unit's boundary. The original `S.Hierarchy`, chamber realization, and complete `R.Oriented S` covariance remain explicit inputs. The separate whole-word train-limit unit reconstructs the `Core.emerges` limit used below. No physical field space, word order, label family, or regulator route is replaced.

## 1. The actual word and operator contracts

The source `L.Word` is a finite ordered list of pairs consisting of a point of the original Euclidean space `E4` and a token of the full register `L`. `distinct w` means that its point list is injective. For an axis `a`, `Positive w a` adds strict positivity of every point's `a` coordinate; `Future L a` is this positive-word subtype. `carry w x` translates all points by the same full displacement `x`. `reflect w a` reverses the word, reflects its points, and applies the original reflected-token action, including conjugation. These are the source operations in [Euclid/Words.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Words.lean).

In [OS/Slabs.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Slabs.lean), `d : ℝ≥0` is the actual slab width:

\[
\begin{aligned}
\mathrm{Slab}\ a\ d\ w
&\Longleftrightarrow
0<d\ \land\ \mathrm{Positive}\ w\ a
\ \land\ \forall p\in w,\ p.1\,a<d,\\
\mathrm{raised}\ a\ d\ v
&=\mathrm{carry}\ v(d\,\mathrm{basis}\ a),\\
\mathrm{linked}\ a\ d\ v\ w
&=v\mathbin{++}\mathrm{raised}\ a\ d\ w,\\
\mathrm{opposite}\ a\ d\ v
&=\mathrm{raised}\ a\ d(\mathrm{reflect}\ v\ a),\\
(\mathrm{entering}\ h\ v).\mathrm{val}
&=w\mathbin{++}\mathrm{raised}\ a\ d\ v.\mathrm{val}
\qquad(h:\mathrm{Slab}\ a\ d\ w).
\end{aligned}
\]

The source `constrained D R w` bounds every token's grade by `D` and its raw reference norm by `R`. `buffer a r d w` requires pairwise point distance at least `r` in the original `cubedist`, and each point's time coordinate between `r` and `d-r`. The parameter `r` is positive and at most one in the uniform bound.

For a chamber `V : Chamber S a`, `V.GNS.plant` maps every complete positive word into the original Hilbert space. The dense set is the **linear span** of all such vectors. The inner product is linear in its second entry and satisfies

\[
\langle V.\mathrm{GNS.plant}\ v,
        V.\mathrm{GNS.plant}\ w\rangle
=S.\mathrm{gram}\ a\ v.\mathrm{val}\ w.\mathrm{val}
=S.\mathrm{expect}
  (\mathrm{reflect}\ v.\mathrm{val}\ a\mathbin{++}w.\mathrm{val}).
\]

The original `Spread V` asks for bounded operators `place d w` with

\[
\mathrm{place}\ d\ w(V.\mathrm{GNS.plant}\ v)
=V.\mathrm{GNS.plant}(\mathrm{entering}\ h\ v).
\tag{1.1}
\]

Its bound `AllCopy` chooses `C > 0` and a natural exponent `A` **after `D,R` and before the word, its length, width, buffer and exterior vector**:

\[
\|\mathrm{place}\ d\ w\|
\le\mathrm{Spread.radius}\ C\ A\ w\ r
=C^{w.\mathrm{length}}
 \left(\frac{w.\mathrm{length}}r\right)^{A\,w.\mathrm{length}}.
\tag{1.2}
\]

The following argument constructs these operators; (1.1)–(1.2) are the target contracts.

## 2. The full replicated word entering `QRead`

In [OS/Train.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Train.lean), the original `ride` alternates the slab with its reflected opposite:

\[
\mathrm{ride}\ h\ v\ q
=\bigl(\mathrm{entering}(\mathrm{mirrorsSlab}\ h)
       \circ\mathrm{entering}\ h\bigr)^{[q]}v.
\]

The bracketed exponent means `q` iterated compositions. The source assertion is

\[
\mathrm{QRead}\ S\ A\ h
\Longleftrightarrow
\forall v:\mathrm{Future}\ L\ a,\
\exists B:\mathbb R,\ \forall q:\mathbb N,
\quad
\left\|S.\mathrm{gram}\ a
 (\mathrm{ride}\ h\ v\ q).\mathrm{val}
 (\mathrm{ride}\ h\ v\ q).\mathrm{val}\right\|
\le B A^{4q}.
\tag{2.1}
\]

`B` may depend on the exterior word `v`; it is independent of `q`. No bounded slab operator is used in this definition.

The complete list identities in [Next/PHASE/Trains.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Trains.lean) use the source's private `train`, `ends`, and `twins`:

\[
\begin{aligned}
\mathrm{train}\ d\ w\ 0&=[],\\
\mathrm{train}\ d\ w\ (q+1)
&=\mathrm{linked}\ \mathrm{timeAxis}\ (d+d)
 \bigl(\mathrm{linked}\ \mathrm{timeAxis}\ d
       (\mathrm{opposite}\ \mathrm{timeAxis}\ d\ w)\ w\bigr)
 (\mathrm{train}\ d\ w\ q),\\
\mathrm{ends}\ d\ q&=(d+d)q,\\
\mathrm{twins}\ w&=\mathrm{reflect}\ w\ \mathrm{timeAxis}
                         \mathbin{++}w,\\
(\mathrm{ride}\ h\ v\ q).\mathrm{val}
&=\mathrm{train}\ d\ w\ q
 \mathbin{++}\mathrm{raised}\ \mathrm{timeAxis}
                  (\mathrm{ends}\ d\ q)\ v.\mathrm{val}.
\end{aligned}
\tag{2.2}
\]

Consequently

\[
\begin{aligned}
(\mathrm{train}\ d\ w\ q).\mathrm{length}
 &=2q\,w.\mathrm{length},\\
(\mathrm{twins}(\mathrm{train}\ d\ w\ q)).\mathrm{length}
 &=4q\,w.\mathrm{length},\\
\bigl(\mathrm{twins}(\mathrm{raised}\ \mathrm{timeAxis}
          (\mathrm{ends}\ d\ q)\ v.\mathrm{val})\bigr).\mathrm{length}
 &=2v.\mathrm{val.length}.
\end{aligned}
\tag{2.3}
\]

`train_twins` is a permutation of the **complete** reflected Gram word into these two complete lists. `S.order` with the original symmetric hierarchy permits that permutation. It does not replace a joint expectation by a product of expectations.

The source proves the separation needed by the mixed-cell bound in three parts. `train_buffer` preserves the slab buffer across every concatenation; `exterior_gap` preserves the exterior buffer under translation and reflection; `cross_gap` uses the full main train's interval

\[
-\mathrm{ends}\ d\ q+r
\le x.1\,\mathrm{timeAxis}
\le\mathrm{ends}\ d\ q-r
\]

and the exterior copies outside that interval. Thus the main/main and main/exterior separations are at least `r`, while the two complete exterior copies use their own positive buffer `t`.

When `Covered C.S d m` holds, the width is an integer multiple of `C.S.a m`. Every main insertion then has the same residue pattern as one of the `2*w.length` points in `twins w`. This count is independent of `q`. The original `suit`, `train_suit`, and `suit_pairs` preserve the entire reflected-token identity, including conjugation.

For the original scale indices `m ≤ k ≤ l ≤ b`, the exact headroom conditions are

\[
\begin{aligned}
2w.\mathrm{length}\;2(5C.S.a\ k)&<C.S.a\ m,\\
2v.\mathrm{val.length}\;2(3C.S.a\ b)&<C.S.a\ l.
\end{aligned}
\tag{2.4}
\]

Here `Single C token A k` is the source's complete one-token oriented-multiplet budget, including all its signed/reflected centered-test and stencil-fit conditions. `words_bound` applies the imported mixed-cell `point_bound` with the complete main pattern list and both complete exterior copies. `travel_price` therefore obtains

\[
\boxed{
\left\|S.\mathrm{gram}\ \mathrm{timeAxis}
 (\mathrm{ride}\ h\ v\ q).\mathrm{val}
 (\mathrm{ride}\ h\ v\ q).\mathrm{val}\right\|
\le B^{2v.\mathrm{val.length}}
     A^{w.\mathrm{length}(4q)}.
}
\tag{2.5}
\]

The statement is valid for every `q`, including zero. `A` pays each main token; `B` pays each exterior token. The inputs to `point_bound` remain explicit: actual `C.Makes`, `f.PointLimits C S`, the hierarchy's smoothness, full separation, both scale headrooms, and the same ordered `f.late` budgets. The cell estimate and its full generic-point passage are retained at this unit's analytic boundary.

## 3. The uniform scale calculation producing `Seats`

The quantitative supplier is [Next/PHASE/Seats.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Seats.lean).

First, `mirror_ball` bounds the norms of every signed action on every grade at most `D`, before choosing the word. It uses the finitely many operator norms of `L.mirrorGroup`, then norm preservation under conjugation. It does not assume that the raw signed action is isometric.

`CellHyp.centered` with its source parameters `ε = 1` and additive slack `η = 1` gives, at a fixed grade `d`, a bound of the form

\[
A(C.S.a\ k)^{-(d+1)}+1
\le(A+1)(C.S.a\ k)^{-(d+1)},
\]

because `0 < C.S.a k ≤ 1`. Taking finite maxima over the grades and all frames proves `rates`: there are `F,P,B` with `B > 0`, with the proof's actual `P = D+1`, such that

\[
\begin{gathered}
k\ge F,\quad v.1\le D,\quad\|v.2\|\le R\\
\Longrightarrow
f.\mathrm{late}\bigl(
\mathrm{Single}\ C\ v
 [B(C.S.a\ k)^{-P}]\ k\bigr).
\end{gathered}
\tag{3.1}
\]

The finite maxima are chosen before the number of main tokens and before the number of replicas.

The mesh estimate in [Lattice/Scale.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Scale.lean) is an actual consequence of `Schedule.Gentle`. Eventually its logarithmic ratio is less than one, so the block side is less than `(Q.a m)⁻¹`, and

\[
Q.a(m+1)=\frac{Q.a\ m}{(Q.\mathrm{block}\ m).\mathrm{val}}
\ge(Q.a\ m)^2.
\]

The minimum of one and the finitely many preceding positive ratios produces a common `c > 0` with `c*(Q.a m)^2 ≤ Q.a(m+1)` for every `m`.

The original `At Q F m ε` means that `m ≥ F` is the first scale with `Q.a m < ε`. `Halves.thickness` therefore produces `t > 0` such that

\[
0<\varepsilon\le1,\quad \mathrm{At}\ Q\ F\ m\ \varepsilon
\Longrightarrow t\varepsilon^2\le Q.a\ m.
\tag{3.2}
\]

At `m = F`, use `ε² ≤ 1`; otherwise the preceding scale has size at least `ε`, so the mesh inequality applies. This is the entire first-scale argument.

The local variables in `room_for` are precisely

\[
b=\frac{t}{32^2},\qquad
s=\min(b/21,1),\qquad
\delta=s(r/n)^2,
\]

where `n` is the source's positive natural length parameter. For `0 < r ≤ 1`, `n ≥ 1`, and `At Q F m (r/32)`, choose `k` as the first scale after `F` below `δ`. Then `0 < δ ≤ 1`,

\[
\begin{aligned}
20n\,Q.a\ k
&<20n\delta
 =20s\,r^2/n\\
&\le20s\,r^2
\le b r^2
\le Q.a\ m,
\end{aligned}
\]

and the first-scale lower bound gives

\[
\boxed{
t s^2(r/n)^4=t\delta^2\le Q.a\ k.
}
\tag{3.3}
\]

`Q.a k < Q.a m` implies `m ≤ k`. Thus `room_for` supplies both the exact main headroom in (2.4) and a fourth-power lower price on the chosen scale.

In `replicas`, the source renames the positive rate constant from (3.1) to `J`, the positive coefficient from (3.3) to `c`, and sets

\[
B=J(c^{-1})^P,\qquad
A=J(C.S.a\ k)^{-P}.
\]

With `n = w.length > 0`, (3.3) gives

\[
\begin{aligned}
A^{w.\mathrm{length}}
&\le
\left[J(c^{-1})^P
       \left(\frac{w.\mathrm{length}}r\right)^{4P}
\right]^{w.\mathrm{length}}\\
&=B^{w.\mathrm{length}}
  \left(\frac{w.\mathrm{length}}r\right)^{4P\,w.\mathrm{length}}\\
&=\mathrm{Spread.radius}\ B\ (4P)\ w\ r.
\end{aligned}
\tag{3.4}
\]

For each exterior `v`, `future_reach` and `affordable` supply its positive slab and buffer. The proof chooses `l ≥ k` small enough for that buffer, then `b ≥ l` and the exterior family's threshold, satisfying the second headroom in (2.4). Its local exterior price is `X = Q*(C.S.a b)⁻¹^K`; here `Q,K` are the rate witnesses for this exterior family. These choices occur before `q`. Combining (2.5) with (3.4) proves (2.1) with

\[
\text{exterior constant }X^{2v.\mathrm{val.length}},
\qquad
\text{base }\mathrm{Spread.radius}\ B\ (4P)\ w\ r.
\tag{3.5}
\]

In the actual Tiled application, travel_price uses the sub-width
buffer r/2, while room_for and Spread.radius retain the original r.
The chosen mesh satisfies C.S.a m < r/32 < r/2. Thus the narrowed
buffer meets travel_price's hypothesis without changing the price
in (3.4) or inserting an additional power of two.

The exact sub-width argument is in [OS/Halves.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Halves.lean). If the original width is `e`, `Q.a m < r/32`, and the word has buffer `r`, `narrow` uses its local

\[
s=Q.a\ m,\qquad
n=\lfloor e/s\rfloor,\qquad
d=ns.
\]

Then

\[
d\le e<d+s,
\qquad
p.1\,\mathrm{timeAxis}\le e-r
<d+s-r<d-r/2.
\]

The lower margin is still at least `r/2`, all pair distances are still at least `r/2`, and a nonempty word makes `d > 0`. Thus `d` is a covered valid sub-width, chosen before the exterior word. The final `seats` theorem applies this construction to exactly

\[
s.\mathrm{cutoff},\quad s.\mathrm{kernel},\quad
s.\mathrm{generic},\quad s.\mathrm{copies}
\]

of the same `Spec.Seed C f S`. It produces the original `Bid.Bench C S`. The corrected detectors are not inputs to this slab-bound step.

## 4. From every finite word sum to a bounded operator

The source `Voice L a` is the space of finite complex linear combinations of complete positive words. `Up h` is the linear extension of `entering h` on that space, and `V.GNS.stems` evaluates a finite combination in the full Hilbert space. These finite combinations are not field-coordinate expansions.

`realignment` in `Slabs.lean` translates the **entire reflected concatenation** by the slab width and uses reflection twice. With the source hierarchy's homogeneity, it gives `enroll`:

\[
\langle V.\mathrm{GNS.stems}(\mathrm{Up}\ h\ p),
        V.\mathrm{GNS.stems}\ q\rangle
=
\langle V.\mathrm{GNS.stems}\ p,
        V.\mathrm{GNS.stems}
          (\mathrm{Up}(\mathrm{mirrorsSlab}\ h)\ q)\rangle.
\tag{4.1}
\]

The complete generic argument is `Drive.against`. Its original symbols are linear maps `A,B : V →ₗ[ℂ] V`, a linear map `X : V →ₗ[ℂ] H`, and a positive real `D`. Its assumptions are

\[
\langle X(Av),Xw\rangle=\langle Xv,X(Bw)\rangle,
\qquad
\forall v,\ \exists C,\ \forall n,\quad
\|X((B\circ A)^n v)\|\le CD^{2n}.
\]

The proof introduces its source-local

\[
T=B\circ A,\qquad
d(n)=\frac{\|X(T^n v)\|}{D^{2n}},\qquad
s=\sup_n d(n).
\]

The growth assumption makes `s` finite, and `d(n) ≥ 0`. Iterating the adjoint relation gives

\[
\langle Xv,X(T^{2n}v)\rangle
=\langle X(T^n v),X(T^n v)\rangle,
\]

so

\[
\begin{aligned}
d(n)^2
&=\frac{\left|\langle Xv,X(T^{2n}v)\rangle\right|}{D^{4n}}\\
&\le\|Xv\|\,d(2n)
\le\|Xv\|s.
\end{aligned}
\]

Taking the supremum gives `s ≤ √(‖Xv‖s)`, hence `s² ≤ ‖Xv‖s`, and therefore `s ≤ ‖Xv‖`. The `n = 1` and adjoint identities now give

\[
\begin{aligned}
\|X(Av)\|^2
&=\left|\langle Xv,X(Tv)\rangle\right|\\
&\le\|Xv\|\,\|X(Tv)\|
\le D^2\|Xv\|^2.
\end{aligned}
\]

Both sides of the desired norm inequality are nonnegative, so

\[
\boxed{\|X(Av)\|\le D\|Xv\|.}
\tag{4.2}
\]

For `OS.size`, the generic maps are the original `Up h`, `Up (mirrorsSlab h)`, and `V.GNS.stems`. The source identity `fed` states, for a single complete word `i` with coefficient `p`,

\[
V.\mathrm{GNS.stems}
 \left((\mathrm{Up}(\mathrm{mirrorsSlab}\ h)
          \circ\mathrm{Up}\ h)^n
       (\mathrm{Finsupp.single}\ i\ p)\right)
=p\,V.\mathrm{GNS.plant}(\mathrm{ride}\ h\ i\ n).
\]

If `Q` is the exterior constant supplied by `QRead` for `i`, its `n = 0` case gives `Q ≥ 0`. Thus

\[
\begin{aligned}
\|p\,V.\mathrm{GNS.plant}(\mathrm{ride}\ h\ i\ n)\|^2
&\le |p|^2 Q A^{4n},\\
\|p\,V.\mathrm{GNS.plant}(\mathrm{ride}\ h\ i\ n)\|
&\le |p|\sqrt Q\,A^{2n}.
\end{aligned}
\]

Induction under addition supplies a finite growth constant for every finite word sum. That constant may depend on the sum; (4.2) removes it from the final operator bound:

\[
\|V.\mathrm{GNS.stems}(\mathrm{Up}\ h\ v)\|
\le A\|V.\mathrm{GNS.stems}\ v\|.
\tag{4.3}
\]

In particular, a null input sum has a null output sum. The original `Kernel.Gram.by_bound` in [Hilbert/Kolmogorov.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Hilbert/Kolmogorov.lean) extends this bounded map from the dense word span. Its `extendOfNorm` gives exactly

\[
\exists P:V.\mathrm{GNS.H.Op},\quad
\|P\|\le A,\qquad
P(V.\mathrm{GNS.plant}\ i)
=V.\mathrm{GNS.plant}(\mathrm{entering}\ h\ i).
\tag{4.4}
\]

This is `OS.producer`; boundedness is a conclusion.

## 5. Padding to the complete width and choosing one `Spread`

The active constructor is [Work/B01.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B01.lean), using `Bid.Bench` rather than assuming the stronger `Tiled` interface directly.

For a nonempty complete word of width `d`, `Bench` gives a sub-width `s ≤ d` and (2.1) with base `Spread.radius C₀ A w r`. `producer` supplies `P` at width `s`. The operator at the requested width is exactly

\[
P\circ V.\mathrm{flow.E}(d-s).
\tag{5.1}
\]

The forward heat evolution acts first. Its norm calculation is

\[
\|P\circ V.\mathrm{flow.E}(d-s)\|
\le\|P\|\,\|V.\mathrm{flow.E}(d-s)\|
\le\|P\|
\le\mathrm{Spread.radius}\ C_0\ A\ w\ r.
\]

The complete word readback is

\[
\begin{aligned}
P\bigl(V.\mathrm{flow.E}(d-s)(V.\mathrm{GNS.plant}\ x)\bigr)
&=P\bigl(V.\mathrm{GNS.plant}(\mathrm{travel}\ x(d-s))\bigr)\\
&=V.\mathrm{GNS.plant}
  \bigl(w\mathbin{++}\mathrm{raised}\ \mathrm{timeAxis}\ s
          (\mathrm{raised}\ \mathrm{timeAxis}(d-s)\ x.\mathrm{val})\bigr)\\
&=V.\mathrm{GNS.plant}
  \bigl(w\mathbin{++}\mathrm{raised}\ \mathrm{timeAxis}\ d\ x.\mathrm{val}\bigr),
\end{aligned}
\tag{5.2}
\]

where `s+(d-s)=d` uses `s ≤ d` in the nonnegative real widths. In (5.2), applying `plant` to the displayed lists means their original positive-word subtype supplied by `entering` and `travel`; no new choice of vectors is made.

For the empty word, take `V.flow.E d` directly. Its norm is at most one, and the source's `Spread.radius` is exactly one at length zero.

`affordable` supplies finite grade and raw-norm caps and a positive buffer for every valid finite slab: all its point distances and both finite collections of strict boundary distances have a common positive lower margin. Thus `Work.B01.answer` can choose an operator for every valid `(d,w)`. At invalid slab arguments, the existence proof uses the zero operator; the readback obligation is vacuous there.

The initially chosen operator and any later operator satisfying (1.1) agree on every complete positive-word vector. By linearity they agree on its span, and by continuity and `Gram.whole` they agree on the full Hilbert space. The source `by_bud` therefore transfers every fixed-`D,R` bound to this single chosen `Spread`. It proves (1.2) with the required quantifier order, rather than choosing a different family for each desired estimate.

The same dense-word argument in `Spread.blank`, `concatenate`, `adjoints`, and `perpendicular` gives the exact laws

\[
\begin{aligned}
P.\mathrm{place}\ d\ []&=V.\mathrm{flow.E}\ d,\\
P.\mathrm{place}(d+e)(\mathrm{linked}\ a\ d\ u\ v)
&=(P.\mathrm{place}\ d\ u)\circ(P.\mathrm{place}\ e\ v),\\
(P.\mathrm{place}\ d\ u)^*
&=P.\mathrm{place}\ d(\mathrm{opposite}\ a\ d\ u),\\
V.\mathrm{flow.U}\ s\circ P.\mathrm{place}\ d\ u
&=P.\mathrm{place}\ d(\mathrm{carry}\ u\ s.\mathrm{val})
       \circ V.\mathrm{flow.U}\ s.
\end{aligned}
\tag{5.3}
\]

The first identity requires `d > 0`; the next two require the corresponding valid slabs, and the adjoint identity also uses `S.Homogeneous`. The last uses the original `s : Cross a`, whose `a` coordinate is zero. The adjoint is the complete reversed and reflected word operator.

## 6. The independent `Steady` inputs

The remainder is the proof in [Ground/Lean.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Lean.lean). It works for an arbitrary original axis `a`, chamber `V : Chamber S a`, hierarchy `H : S.Hierarchy`, rotation action `R : Rotation S`, and full covariance `Y : R.Oriented S`.

The original `Oriented` assertion quantifies over **every `K : Ortho`** and transforms every field label through `R.label K`. It is not restricted to determinant-one rotations. The original word transform is

\[
\mathrm{rotate}\ w\ R\ K
=w.\mathrm{map}\Bigl(
 p\mapsto
 (\mathrm{Ortho.move}\ K\ p.1,
  \mathrm{Ward.expose}(R.\mathrm{label}\ K
                            (S.\mathrm{classTokens}\ p.2)))\Bigr).
\tag{6.1}
\]

`Ground.trans` uses this quotient-label covariance and the original representative readback. For distinct words,

\[
S.\mathrm{expect}(\mathrm{rotate}\ w\ R\ K)
=S.\mathrm{expect}\ w,
\]

and the rotated word remains distinct. `rotated` preserves complete concatenation and the full translated displacement.

The source's `V.flow.orth` is its existing limit operator on the actual heat-fixed subspace, with

\[
V.\mathrm{flow.E}\ t\,x
\longrightarrow V.\mathrm{flow.orth}\ x,
\qquad
V.\mathrm{flow.orth}\ x=x
\quad\text{for }x\in V.\mathrm{flow.ground}.
\tag{6.2}
\]

Its construction and the proof `Core.emerges` are retained exactly as in the original source; the heat-limit calculation is reconstructed in `whole_word_train_limit_derivation.md`. No new operator or physical reduction is introduced here. The subspace in (6.2) is all vectors fixed by every nonnegative-time heat operator; its dimension is not assumed to be one.

## 7. A long displacement written as one complete matrix element

The source `Semigroup.SEP a x` is the original transverse displacement `x - x a * basis a`, equipped with its zero `a`-coordinate proof. For arbitrary complete distinct words `p,q`, `released` chooses real `t,s` so that

\[
v.\mathrm{val}=\mathrm{carry}(\mathrm{reflect}\ p\ a)(t\,\mathrm{basis}\ a),
\qquad
w.\mathrm{val}=\mathrm{carry}\ q(s\,\mathrm{basis}\ a)
\]

are positive words. These are the source's local `v,w,t,s` in `settles`.

Whenever `x a ≥ t+s`, reflection twice and a translation of the entire concatenation yield

\[
\boxed{
S.\mathrm{expect}(p\mathbin{++}\mathrm{carry}\ q\ x)
=\left\langle
V.\mathrm{GNS.plant}\ v,
V.\mathrm{flow.U}(\mathrm{SEP}\ a\ x)
\left[V.\mathrm{flow.E}((x\,a-t-s).\mathrm{toNNReal})
       (V.\mathrm{GNS.plant}\ w)\right]
\right\rangle.
}
\tag{7.1}
\]

The source `toNNReal` is the nonnegative-real coercion of a nonnegative real number here; the inequality makes its value exactly `x a-t-s`. The displacement identity behind (7.1) is

\[
\mathrm{SEP}\ a\ x+(x\,a-t-s)\,\mathrm{basis}\ a
 +(s+t)\,\mathrm{basis}\ a=x.
\]

This retains both complete words and all their labels.

## 8. Fixed normal shifts disappear at large normal separation

The source `ing S p q x` abbreviates the expectation on the left of (7.1). Let the source displacement family `d : ℝ≥0 → E4` satisfy `d i a → +∞`, and let `u` be any fixed real number. In `overtops`,

\[
u'(i)=d(i)+u\,\mathrm{basis}\ a,
\qquad
t(f)(i)=(f(i)\,a-r-s).\mathrm{toNNReal},
\]

where `r,s` are the fixed positive-word placements returned by `settles`. Both `t(d)(i)` and `t(u')(i)` tend to positive infinity. Hence (6.2) gives the source-local difference

\[
D(i)=
V.\mathrm{flow.E}(t(u')(i))(V.\mathrm{GNS.plant}\ w)
-V.\mathrm{flow.E}(t(d)(i))(V.\mathrm{GNS.plant}\ w)
\longrightarrow0.
\]

The transverse parts agree exactly:

\[
\mathrm{SEP}\ a\ u'(i)=\mathrm{SEP}\ a\ d(i).
\]

Although this common transverse displacement can vary arbitrarily with `i`, unitarity gives

\[
\left\|V.\mathrm{flow.U}(\mathrm{SEP}\ a\ d(i))D(i)\right\|
=\|D(i)\|\longrightarrow0.
\]

Applying the fixed left vector in (7.1) proves

\[
\boxed{
\mathrm{ing}\ S\ p\ q(d(i)+u\,\mathrm{basis}\ a)
-\mathrm{ing}\ S\ p\ q(d(i))
\longrightarrow0.
}
\tag{8.1}
\]

This proof has not assumed that transverse translations fix any heat-fixed vector.

## 9. The orthogonal tilt converts a full displacement into that normal shift

For `w : E4` with `w a > 0`, `orients` constructs an actual `K : Ortho` satisfying

\[
\mathrm{Ortho.move}\ K\ w=\|w\|\,\mathrm{basis}\ a,
\qquad
(\mathrm{Ortho.move}\ K(\mathrm{basis}\ a))\,a>0.
\tag{9.1}
\]

The source constructs the orthogonal map as the reflection associated with the full vector difference `w - ‖w‖*basis a`, then converts it to `Ortho` using `columns`. Norm preservation sends the first vector to the second. The sign of the second condition follows from the exact inner product:

\[
\|w\|\,
(\mathrm{Ortho.move}\ K(\mathrm{basis}\ a))\,a
=\langle\mathrm{Ortho.move}\ K\ w,
          \mathrm{Ortho.move}\ K(\mathrm{basis}\ a)\rangle_{\mathbb R}
=w\,a>0.
\]

Thus the transformed family `Ortho.move K (i*basis a)` still has time coordinate tending to positive infinity. Apply (8.1) to this family, the complete rotated words from (6.1), and the fixed normal shift `‖w‖`. The covariance equality translates the result back to

\[
\boxed{
\mathrm{ing}\ S\ p\ q(w+i\,\mathrm{basis}\ a)
-\mathrm{ing}\ S\ p\ q(i\,\mathrm{basis}\ a)
\longrightarrow0.
}
\tag{9.2}
\]

The original `happens` lemma supplies eventual distinctness of each concatenation: every cross-pair normal coordinate difference becomes strictly positive. Each block's internal distinctness is already fixed. Therefore covariance is applied only where its configuration-space hypothesis holds.

## 10. Exact transverse invariance on the entire heat-fixed space

In `rays`, fix `x : Cross a` and complete positive words `p,q`. Its local choice is

\[
w=x.\mathrm{val}+\mathrm{basis}\ a,
\qquad w\,a=1.
\]

Equation (9.2), applied to `reflect p.val a` and `q.val`, gives

\[
\mathrm{ing}\ S(\mathrm{reflect}\ p.\mathrm{val}\ a)q.\mathrm{val}
 (x.\mathrm{val}+(i+1)\mathrm{basis}\ a)
-
\mathrm{ing}\ S(\mathrm{reflect}\ p.\mathrm{val}\ a)q.\mathrm{val}
 (i\,\mathrm{basis}\ a)
\longrightarrow0.
\]

Equation (8.1), with `d(i)=x.val+i*basis a` and `u=1`, gives the same first term minus the term at `x.val+i*basis a`. Subtracting these two convergences yields

\[
\begin{aligned}
&\left\langle V.\mathrm{GNS.plant}\ p,
 V.\mathrm{flow.U}\ x
   (V.\mathrm{flow.E}\ i(V.\mathrm{GNS.plant}\ q))\right\rangle\\
&\quad-
\left\langle V.\mathrm{GNS.plant}\ p,
 V.\mathrm{flow.E}\ i(V.\mathrm{GNS.plant}\ q)\right\rangle
\longrightarrow0.
\end{aligned}
\tag{10.1}
\]

For this fixed `x`, boundedness of `V.flow.U x` and the heat limit (6.2) identify the same limit as

\[
\left\langle V.\mathrm{GNS.plant}\ p,
 V.\mathrm{flow.U}\ x
   (V.\mathrm{flow.orth}(V.\mathrm{GNS.plant}\ q))
-V.\mathrm{flow.orth}(V.\mathrm{GNS.plant}\ q)
\right\rangle=0.
\]

This holds for every complete positive-word test `p`. Its dense linear span separates Hilbert vectors, giving

\[
V.\mathrm{flow.U}\ x
   (V.\mathrm{flow.orth}(V.\mathrm{GNS.plant}\ q))
=V.\mathrm{flow.orth}(V.\mathrm{GNS.plant}\ q).
\]

Both sides are bounded linear maps of the original Hilbert vector. `by_bud` extends equality from every `q` to the whole Hilbert space:

\[
V.\mathrm{flow.U}\ x\circ V.\mathrm{flow.orth}
=V.\mathrm{flow.orth}.
\]

Finally, for any original `w : V.flow.ground`, (6.2) gives exactly

\[
\boxed{V.\mathrm{flow.U}\ x\,w.\mathrm{val}=w.\mathrm{val}.}
\tag{10.2}
\]

This is `Ground.inert`. At `a = timeAxis`, `V.D` is the same original heat-fixed subspace, and (10.2) is precisely `Ground.Steady V`. It is proved before character selection or any assertion of a one-dimensional selected heat ground space.

## 11. Actual insertion into the phase construction

The active binding is [Next/PHASE/Assembly.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Assembly.lean): `vacuum` passes `seats`, `Work.B01.answer`, and the remaining original `Work.B02` through `Work.B18` answers to `Bid.Looms`.

| Actual consumer | Supply established here | Remaining declared input |
|---|---|---|
| `Bid.Looms.first` | `seats s` and `Work.B01.answer` produce one `Spread V` with `AllCopy`. | `Work.B02.answer` adds the original norm regularity and derivative identities to obtain `Spread.Laws`. That proof is not reconstructed here. |
| `Bid.Looms.sale` | `Ground.inert` with `s.kernel` and `H.motion` supplies `Steady V`. | The original local covariance `H.motion`, then the other typed B-series suppliers. |
| `Loom.cleanse` | Its original chamber and slabs satisfy the same `Steady` used by `Ground.resolution` and `Cluster.selects`. | All-character hierarchy, shared countable horizon, selected-phase slab supply, and detector transfer remain their separate original steps. |

The slab bound uses the same unselected `Seed`, and the transverse-invariance proof uses its actual hierarchy and local orthogonal covariance. The later `Loom.cleanse` sequence chooses all character chambers before `Cluster.selects`, then obtains the selected chamber's slabs separately through `Vendor.bags`. This unit does not identify a character state with a periodic-cutoff limit or discard that selected-slab obligation.

The accepted compact-character measure and ground-commutativity notes use the very `Spread` and `Steady` whose immediate producers are reconstructed here. This unit does not reconstruct all of `CellHyp.centered`, the mixed-cell root estimates and generic-point passage behind `point_bound`, the chamber/Gram completion library, the B02 norm-derivative argument, or the remaining phase suppliers. These exact boundaries are recorded in the registry.

## 12. Verification scope

`slab_steady_producer_source_registry.json` records the original files, whole-file hashes, literal declaration tokens and lines, archive comparison paths, inspected bodies, supplier references, and the explicit retained frontier. The associated lexical checker does not execute Lean or prove its edges semantically.

The original full `all` replay and its later audits are separate recorded processes. No source, official driver, proof object, or running target was changed to obtain this derivation. A source-reading acceptance of this note is not a formal-replay completion claim.
