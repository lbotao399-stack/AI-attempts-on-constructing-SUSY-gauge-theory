# The sharp full-word slab bound in every character chamber

Status: bounded reconstruction of `Work.B13.answer`, including its train
estimate, actual character evaluation, sharp operator bound and complete
spread choice. The original all-copy producer, character hierarchy and
resolution remain supplied by their respective original constructions.

Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028`. Standalone comparison:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

Author: ChatGPT, GPT-6 Astra Pro, root. Human operator: Li Botao.
Task: `october-pure-reproduction`, issue 112. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

## 1. Actual objects and the sharp conclusion

The source unselected table is `S`, its chamber is `V`, and its original
slab family is `A : Spread V`. Its resolution is `P : A.Resolution`.
Fix any source character index `i : P.X`, a table `T` with
`P.receives T i`, and any chamber `Z : Chamber T timeAxis` of its hierarchy.
The complete source assumptions used below include `S.Hierarchy`,
`Steady V`, `P.Out` and `T.Hierarchy`. The original `A.Laws` supplies the
all-copy bound used at the final step. [Actual B13 proof][b13]

For every complete word `w` and valid nonnegative width `d`, the source
constructs one bounded operator `U` on the whole Hilbert space `Z.GNS.H`
such that

\[
\begin{aligned}
\|U\|&\le\|A.\operatorname{place}d\,w\|,\\
U(Z.\operatorname{GNS.plant}v)
&=Z.\operatorname{GNS.plant}(\operatorname{entering}(h,v))
\quad\text{for every complete positive word }v.
\end{aligned}
\tag{1.1}
\]

Here `h : Slab timeAxis d w` is the source proof that every position of
`w` is distinct and lies strictly between time zero and `d`.
`entering h v` is the full concatenation of `w` and the whole word `v`
translated forward by `d`. The constant in (1.1) is exactly one.

The conclusion is for every character whose table and hierarchy are
supplied. It precedes the separate almost-everywhere unique-heat
selection. No unique-heat hypothesis occurs in B13.

## 2. Complete-word entrance and the exact train powers

The original map `Ground.X A v` is a bounded complex-linear map from the
complete original heat-fixed space `V.D` into `V.H`. `Ground.standing`
allows it to be read using any strict slab containing the whole positive
word `v`. For the original auxiliary width `e` containing `v`,

\[
\operatorname{Ground.X}(A,v)
=(A.\operatorname{place}e\,v)\circ V.D.\operatorname{subtypeL}.
\tag{2.1}
\]

The source `subtypeL` is the original bounded inclusion of `V.D` in `V.H`.
Using widths `d+e` and the exact ordered slab concatenation,

\[
\begin{aligned}
\operatorname{Ground.X}(A,\operatorname{entering}(h,v))
&=A.\operatorname{place}(d+e)
      (\operatorname{linked}(\operatorname{timeAxis},d,w,v))
        \circ V.D.\operatorname{subtypeL}\\
&=(A.\operatorname{place}d\,w)
       \circ(A.\operatorname{place}e\,v)
       \circ V.D.\operatorname{subtypeL}\\
&=(A.\operatorname{place}d\,w)
       \circ\operatorname{Ground.X}(A,v).
\end{aligned}
\tag{2.2}
\]

This is `x_enter`; it keeps the full operator order. [Whole-word maps][compress]
[Original slab multiplication][slabs]

The source `ride h v n` applies `entering h` followed by
`entering (mirrorsSlab h)` exactly `n` times, starting at `v`. Thus one
successor step is

\[
\operatorname{ride}(h,v,n+1)
=\operatorname{entering}(\operatorname{mirrorsSlab}h,
      \operatorname{entering}(h,\operatorname{ride}(h,v,n))).
\tag{2.3}
\]

The source local operator `u` is `A.place d w`; the source local map `q`
is `Ground.X A (ride h v n)`. The original adjoint identity, including
complete reflected labels and the original translation invariance,
turns (2.2)–(2.3) into

\[
\operatorname{Ground.X}(A,\operatorname{ride}(h,v,n+1))
=(u^*\circ u)\circ q.
\tag{2.4}
\]

The star is the Hilbert adjoint. For the source real bound `D` with
`‖A.place d w‖≤D`, nonnegativity of the norm gives `D≥0`. The exact norm
identity for bounded Hilbert-space maps is

\[
\|u^*\circ u\|=\|u\|^2.
\tag{2.5}
\]

The initial train `n=0` is `v`. For the successor step, composition norms
and the induction hypothesis give

\[
\begin{aligned}
\|\operatorname{Ground.X}(A,\operatorname{ride}(h,v,n+1))\|
&\le\|u^*\circ u\|\,\|q\|\\
&=\|u\|^2\,\|q\|\\
&\le D^2\,\|\operatorname{Ground.X}(A,v)\|\,D^{2n}\\
&=\|\operatorname{Ground.X}(A,v)\|\,D^{2(n+1)}.
\end{aligned}
\tag{2.6}
\]

Hence `x_train` proves, for every natural `n`,

\[
\boxed{
\|\operatorname{Ground.X}(A,\operatorname{ride}(h,v,n))\|
\le\|\operatorname{Ground.X}(A,v)\|\,D^{2n}.
}
\tag{2.7}
\]

The case `D=0` is included in this train estimate. Only the later dense
operator producer requires a strictly positive trial bound.
[Exact train induction][b13] [Train definitions][train]

## 3. Actual character values give the complete diagonal train estimate

The source `P.receives T i` says that the entire expectation of any
distinct word is the value of the fixed character on the actual complete
word algebra element, at every valid placement. Its direct canonical-word
consequence is `Retain.pops`, for its source complete word `u` and
source proof `hu` of distinctness:

\[
P.\operatorname{character}i(M\ A\ u\ hu)
=T.\operatorname{expect}u,
\tag{3.1}
\]

This uses the placement
already chosen in the definition of `M`; no equality of individual point
characters is substituted for a whole-word equality. [Resolution contract][mixture]
[Canonical character read][detect]

The source local `f` is the same character bundled as a bounded
complex-linear functional on `A.algebra`. Its continuity is exactly
`P.Out.values i`. The algebra inherits the original operator norm and is
closed. The proof does not require a bound of one for `‖f‖` or a common
bound on these norms over all character indices.

For a complete positive word `v`, the source algebra element `p` in
`buys` is

\[
p=M\ A\ (\operatorname{reflect}(v,\operatorname{timeAxis})
             \mathbin{++}v)\ (\operatorname{twoSides}(v,v)).
\tag{3.2}
\]

Here `++` is ordered-list concatenation, and `twoSides` supplies complete
distinctness. The original `Ground.slim` identity is

\[
p.\operatorname{val}
=\operatorname{Ground.X}(A,v)^*
       \circ\operatorname{Ground.X}(A,v).
\tag{3.3}
\]

Its proof puts both complete words into their valid slabs, uses the common
shift by the first width, and applies the original slab multiplication
and adjoint laws. It retains the entire map from `V.D` to `V.H`.

Equation (3.1) identifies `f(p)` with the complete Gram diagonal of `T`.
The norm inherited by the algebra and (2.5) therefore give

\[
\begin{aligned}
|T.\operatorname{gram}(\operatorname{timeAxis},v,v)|
&=|f(p)|\\
&\le\|f\|\,\|p\|\\
&=\|f\|\,\|p.\operatorname{val}\|\\
&=\|f\|\,\|\operatorname{Ground.X}(A,v)\|^2.
\end{aligned}
\tag{3.4}
\]

Apply this to the complete word `ride h v n`, then use (2.7). The result is

\[
\begin{aligned}
&|T.\operatorname{gram}(\operatorname{timeAxis},
          \operatorname{ride}(h,v,n),\operatorname{ride}(h,v,n))|\\
&\le\|f\|\,
      \|\operatorname{Ground.X}(A,\operatorname{ride}(h,v,n))\|^2\\
&\le\|f\|\,\|\operatorname{Ground.X}(A,v)\|^2\,D^{4n}.
\end{aligned}
\tag{3.5}
\]

The source `QRead T D h` quantifies first over `v`, then chooses its
constant, then quantifies over every `n`. In (3.5) that constant is exactly

\[
\|f\|\,\|\operatorname{Ground.X}(A,v)\|^2.
\tag{3.6}
\]

It may depend on the complete exterior `v` and on the fixed character;
it is independent of the replica count. There are two copies of the
`2n` operator growth in (2.7), giving exactly `4n` in (3.5).
This is the whole `buys` argument. It uses continuity of the fixed
character, without using the measure's full support or an order-transfer
argument on characters. Those other resolution properties remain part
of the supplied `P.Out` record.

## 4. The original power argument removes the constant

The original `OS.producer` takes a strictly positive `D`, a valid slab,
the character table's actual `T.Hierarchy`, and `QRead T D h`. Its exact
conclusion is a bounded operator with the complete word action and norm
at most `D`. [Original producer][train]

For completeness, the step from (3.5) to that bound retains every finite
word sum. For a source word `v` and scalar coefficient `c`, the Gram norm
identity and (3.5) give

\[
\begin{aligned}
&\|c\,Z.\operatorname{GNS.plant}(\operatorname{ride}(h,v,n))\|^2\\
&\le |c|^2\,\|f\|\,
         \|\operatorname{Ground.X}(A,v)\|^2\,D^{4n},\\
&\|c\,Z.\operatorname{GNS.plant}(\operatorname{ride}(h,v,n))\|\\
&\le |c|\sqrt{\|f\|}\,
         \|\operatorname{Ground.X}(A,v)\|\,D^{2n}.
\end{aligned}
\tag{4.1}
\]

All factors under the square root are nonnegative. Finite-sum induction
and the triangle inequality give a finite growth constant for each
complete formal word sum. No coefficient norm is substituted for the
actual Gram norm.

In the generic source `Drive.against`, the maps `A,B` are the two formal
word insertions, `X` is the map from formal word sums to their Hilbert
vectors, and `T=B∘A`. For a fixed formal word sum `v`, its original
normalized growth and supremum are

\[
d(n)=\frac{\|X(T^n v)\|}{D^{2n}},\qquad s=\sup_n d(n).
\tag{4.2}
\]

This paragraph uses only those local names from `Drive.against`; they
are distinct from the physical table `T` and slab family `A` above.
The fixed growth constant makes `s` finite. Iterating the exact adjoint
relation and applying the Hilbert inner-product inequality gives

\[
d(n)^2\le\|Xv\|\,d(2n)\le\|Xv\|\,s,
\qquad
s\le\sqrt{\|Xv\|\,s},
\qquad
s^2\le\|Xv\|\,s,
\qquad
0\le s\le\|Xv\|.
\tag{4.3}
\]

If `s=0` the last inequality is immediate; otherwise cancellation of
positive `s` proves it. The original adjoint relation at the first power
then yields

\[
\|X(Av)\|^2
=|\langle Xv,X(Tv)\rangle|
\le\|Xv\|\,\|X(Tv)\|
\le D^2\|Xv\|^2.
\tag{4.4}
\]

The nonnegative square roots give `‖X(Av)‖≤D‖Xv‖`. In particular,
every null input word sum has a null output. `Gram.by_bound` extends
this map from the full dense word span with operator norm at most `D`.
The character/exterior factor (3.6) is absent from that final norm bound.
The original slab unit separately reconstructs this same complete power
and extension argument; no alternate producer is installed here.
[Dense extension][gram]

## 5. One operator has the sharp bound, also when the original norm is zero

In `actual`, the source local number is

\[
c=\|A.\operatorname{place}d\,w\|\ge0.
\tag{5.1}
\]

For every real `D>c`, (3.5) and the original producer yield an operator
with norm at most `D` and the same complete word action. Choose the
operator `U` produced at `D=c+1` once and retain it.

Suppose `‖U‖>c`. The source selects a real number `D` strictly between
these two values:

\[
0\le c<D<\|U\|.
\tag{5.2}
\]

Let `U'` be the operator supplied at that `D`. Its action on every
complete word vector is identical to that of `U`:

\[
U'(Z.\operatorname{GNS.plant}v)
=Z.\operatorname{GNS.plant}(\operatorname{entering}(h,v))
=U(Z.\operatorname{GNS.plant}v).
\tag{5.3}
\]

The original `Z.GNS.by_bud` therefore gives `U'=U` on the whole Hilbert
space. Its norm bound contradicts (5.2):

\[
\|U\|=\|U'\|\le D<\|U\|.
\tag{5.4}
\]

Consequently

\[
\boxed{\|U\|\le c=\|A.\operatorname{place}d\,w\|.}
\tag{5.5}
\]

The argument remains valid when `c=0`, in which case `U=0`. It needs no
division by `c`, no positive lower bound for the original operator, and
no convergence theorem for a sequence of different operators.

## 6. A single spread and the unchanged all-copy constants

The source `answer` first constructs one operator `U(d,w)` for every
width and every complete word. For valid slabs it uses (1.1); for invalid
arguments it uses zero, where the readback obligation is vacuous. This
choice is made before requesting any grade or raw-norm cap.

These operators form one `B : Spread Z`. The exact all-copy transfer is

\[
\begin{aligned}
\|B.\operatorname{place}d\,w\|
&\le\|A.\operatorname{place}d\,w\|\\
&\le K^{w.\operatorname{length}}
    \left(\frac{w.\operatorname{length}}r\right)^{J\,w.\operatorname{length}}.
\end{aligned}
\tag{6.1}
\]

Here `K>0` and the natural number `J` are exactly the witnesses from
the original `A.Laws.cap D R`, for the source grade cap `D` and raw norm
cap `R`. The full conditions are the same constrained word, strict slab,
`0<r≤1`, and original buffer. The new spread uses exactly these `K,J`,
for every valid width, word length and buffer. No extra character norm,
exterior constant or replica count enters (6.1).

The same original witnesses consequently work for each supplied character
chamber. Each chamber has its own spread on its own complete Hilbert
space; the quantified bound and its constants are shared.

## 7. Actual use and remaining boundaries

`Bid.Looms` passes the entire character's `Scripts.reads` and
`Scripts.loci` to B13. It then invokes B02 on this very `B`, the same
character table, `Scripts.sees` and `Scripts.deriv`, using the original
unselected differential plan. This gives `Vendor.bags` with
`Spread.Laws`, so its norm bounds and derivative laws concern the same
chosen spread. `cleanse` fixes chambers for all characters before phase
selection and invokes `bags` for the selected chamber afterward.
[Looms binding][market] [Character services][phase] [Concrete assembly][assembly]

The formal B13 bid also carries additional algebra/Theme/local data used
elsewhere in the phase construction; its direct proof does not separately
use them to strengthen (6.1). In particular it needs no unique ground
state in the character chamber. This all-character bound does not assert
that every character satisfies the later almost-everywhere conclusion,
or that a character table is a selected periodic-cutoff limit.

The underlying unselected all-copy estimate, original Steady and
whole-word identities, the existence and kernel properties of the
character tables, and the original resolution are explicit inputs.
The generic power and dense extension are the unchanged original
suppliers; their bounded reconstruction is also available in the slab
unit. The exact Hilbert norm identity (2.5) is read from the pinned
Mathlib source, with standard operator and completion facts retained as
library inputs. No original source or official replay was modified and
no additional Lean command was run. The source registry is lexical;
complete formal acceptance remains with the running official replay.

[b13]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B13.lean
[compress]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Compress.lean
[slabs]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Slabs.lean
[train]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Train.lean
[mixture]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Mixture.lean
[detect]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Detect.lean
[gram]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Hilbert/Kolmogorov.lean
[market]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Market.lean
[phase]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Phase.lean
[assembly]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/PHASE/Assembly.lean
