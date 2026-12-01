# The complete-word train limit before commutativity

Task: [#112, october-pure-reproduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112). Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `pure_ym_replay`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`. Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028/`.

This unit derives `Ground.receives`, `future_train`, `inside` and `arcs` using the original chamber, semigroup and whole-word slab operators. It supplies the ordered-product limit used by the commutativity derivation. The original construction of `V.D`, its source operators and the map named `V.flow.orth` is retained. The hierarchy, slab existence and `Steady V` are explicit upstream inputs; they are not consequences of the argument below.

## 1. The actual chamber contracts and its time limit

The source's names are `S : Table L`, `V : Chamber S timeAxis`, `P : Spread V`, `H : Steady V` and `Y : S.Hierarchy`. The chamber carries the complete Hilbert-space operators `V.flow.E` at nonnegative real times and `V.flow.U` at transverse displacements. In the first three identities below, the time arguments are nonnegative reals; in the last identity, `s : Cross timeAxis` and `x : V.H`. Their exact contracts include

\[
\begin{aligned}
V.\mathrm{flow.E}(t+s)
 &=V.\mathrm{flow.E}(t)\circ V.\mathrm{flow.E}(s),\\
\|V.\mathrm{flow.E}(t)\|&\le1,\\
V.\mathrm{flow.E}(t)^{*}&=V.\mathrm{flow.E}(t),\\
\|V.\mathrm{flow.U}(s)x\|&=\|x\|.
\end{aligned}
\]

`V.atBirth` and `V.across` identify these operators with time and transverse translations of every complete positive-time word vector. The fixed-space condition `Steady V` says that every vector of the source's `V.D` is fixed by every `V.flow.U s`. These are complete-vector identities in the original chamber. [Semigroup contract][flow] · [Chamber translation interface][dynamics] · [Steady interface][compress]

The time limit used in this unit is the source theorem `Semigroup.emerges`:

\[
\lim_{t\to+\infty}V.\mathrm{flow.E}(t)x
=V.\mathrm{flow.orth}(x)
\qquad (x\in V.H).
\]

For clarity, its convergence estimate can be recovered directly from the source proof, without assuming a spectral gap or a rate. In this paragraph, `S` is the literal local semigroup name in `YM/OS/Core.lean`, and `f t := S.E t x`, `c := inf_t ‖f t‖²` are that proof's local names, with the infimum over all nonnegative times. For `u ≤ v`, contraction gives

\[
\|f(v)\|
=\|S.E(v-u)f(u)\|
\le\|f(u)\|.
\]

The squared norms therefore decrease to `c ≥ 0`. Self-adjointness and the semigroup law give the next identity, where the real squared norm is included in the complex numbers:

\[
\langle f(u),f(v)\rangle
=\langle x,f(u+v)\rangle
=\left\|f\!\left(\frac{u+v}{2}\right)\right\|^2.
\]

For `u ≤ v`, `(u+v)/2 ≤ v`, so

\[
\begin{aligned}
\|f(u)-f(v)\|^2
&=\|f(u)\|^2+\|f(v)\|^2
 -2\left\|f\!\left(\frac{u+v}{2}\right)\right\|^2\\
&\le\|f(u)\|^2-\|f(v)\|^2\\
&\le\|f(u)\|^2-c.
\end{aligned}
\]

For every `ε > 0`, choose the source's `N` with `‖f N‖² < c + ε²`. For `N ≤ u ≤ v`, the same calculation gives

\[
\|f(u)-f(v)\|^2
\le\|f(u)\|^2-c
\le\|f(N)\|^2-c
<\varepsilon^2.
\]

If the two times have the opposite order, interchange them in this symmetric distance. Thus the family is Cauchy at positive infinity. Completeness gives its limit, the source's `y`. For each fixed `t ≥ 0`, continuity and the cofinal time shift give

\[
S.E(t)y
=\lim_{u\to+\infty}S.E(t)f(u)
=\lim_{u\to+\infty}f(t+u)
=y.
\]

For each vector `u` fixed by the time semigroup, self-adjointness gives

\[
\langle f(t),u\rangle=\langle x,S.E(t)u\rangle=\langle x,u\rangle,
\qquad
\langle x-y,u\rangle=0.
\]

The source identifies this limit with its already constructed `S.orth x`. In particular, the last inner-product equality and conjugate symmetry give the exact pairing rule

\[
\langle u,S.\mathrm{orth}(x)\rangle=\langle u,x\rangle
\qquad\text{for every time-fixed vector }u.
\]

The construction and characterization of that source map remain part of the chamber interface retained here; no replacement operator is introduced. The displayed Cauchy estimate establishes convergence without specifying its rate. [Exact source time-limit proof][core]

## 2. A varying transverse displacement does not spoil the limit

This is `Ground.receives`. Its literal variables are `v : ℕ → V.H`, `x : V.H`, `u : ℕ → ℝ≥0`, and `s : ℕ → Cross timeAxis`, with

\[
v(i)\longrightarrow x,
\qquad u(i)\longrightarrow+\infty.
\]

The target `V.flow.orth x` lies in the original fixed space, so `H : Steady V` gives

\[
V.\mathrm{flow.U}(s(i))\bigl(V.\mathrm{flow.orth}(x)\bigr)
=V.\mathrm{flow.orth}(x)
\]

for every `i`. The full norm estimate is

\[
\begin{aligned}
&\left\|V.\mathrm{flow.U}(s(i))
 \bigl(V.\mathrm{flow.E}(u(i))v(i)\bigr)
 -V.\mathrm{flow.orth}(x)\right\|\\
&\quad=
 \left\|V.\mathrm{flow.E}(u(i))v(i)-V.\mathrm{flow.orth}(x)\right\|\\
&\quad\le
 \left\|V.\mathrm{flow.E}(u(i))(v(i)-x)\right\|
 +\left\|V.\mathrm{flow.E}(u(i))x-V.\mathrm{flow.orth}(x)\right\|\\
&\quad\le
 \|v(i)-x\|
 +\left\|V.\mathrm{flow.E}(u(i))x-V.\mathrm{flow.orth}(x)\right\|
 \longrightarrow0.
\end{aligned}
\]

Each summand is eventually smaller than `ε/2`. No bound on the displacement sequence `s` occurs in this estimate: its action is isometric and fixes the target exactly. The result is

\[
\boxed{\displaystyle
\lim_{i\to\infty}V.\mathrm{flow.U}(s(i))
 \bigl(V.\mathrm{flow.E}(u(i))v(i)\bigr)
=V.\mathrm{flow.orth}(x).}
\]

The fixed-space premise `H` is essential here and remains supplied by the separate `Ground.inert` argument in the actual construction. [Actual two-term estimate][moments]

## 3. Exact anchored concatenation of positive-time whole words

The source's `Car L` pairs a complete distinct word with a displacement sequence. `all q i` concatenates the complete translated words in the list `q`; `line q` requires every earlier/later time separation to tend to positive infinity. `starU P q` is the original ordered product of the `M` operators of the complete core words in `q`. Their exact definitions are recorded in the [commutativity derivation](ground_commutativity_derivation.md). Commutativity has not yet been used in this unit.

`future_train` first assumes that every word in `w :: q` is already positive-time. Its anchored word is the source's

\[
f(i)=\mathrm{carry}\bigl(\mathrm{all}\,(w::q)\,i\bigr)(-w.2(i)).
\]

The auxiliary `door` is the literal source function that returns the word with its positive-time proof when that proof holds and otherwise returns the empty positive-time word. The theorem proves eventual positivity of `f`, so only its first branch is used in the eventual identities and the limit.

For an empty tail,

\[
f(i)=\mathrm{carry}\bigl(\mathrm{carry}\,w.1.\mathrm{val}\,(w.2(i))\bigr)(-w.2(i))
=w.1.\mathrm{val}.
\]

`Ground.coming` gives the exact constant limit

\[
V.\mathrm{GNS.plant}\langle w.1.\mathrm{val},hw\rangle
=X\,P\,\langle w.1.\mathrm{val},hw\rangle(V.\mathrm{omega0}),
\]

where `X P` is the source's bounded positive-word operator from `V.D` to `V.H`, and `hw` is the positivity proof. The empty ordered product acts as the identity. [Positive-word operators][compress]

For the induction step, write the tail exactly as the source does, `v :: q`. Use its local functions and vectors

\[
\begin{aligned}
Q(i)&=\mathrm{all}\,(v::q)\,i,\\
g(i)&=\mathrm{carry}\,(Q(i))(-v.2(i)),\\
Y(i)&=v.2(i)-w.2(i),\\
p(i)&=Y(i)(\mathrm{timeAxis}),\\
D(i)&=\mathrm{Real.toNNReal}\bigl(p(i)-(d:\mathbb R)\bigr),\\
b(i)&=\mathrm{Semigroup.SEP}\,\mathrm{timeAxis}\,(Y(i)),\\
L&=(\mathrm{starU}\,P\,(q.\mathrm{map}\,\mathrm{Prod.fst})).\mathrm{val}(V.\mathrm{omega0}),\\
l&=X\,P\,\langle v.1.\mathrm{val},hv\rangle(L).
\end{aligned}
\]

Here `d : ℝ≥0` and `hd` are a single slab width and proof for the first complete positive word, supplied by `future_reach`; `hv` is the positivity proof for `v.1.val`. These names are the source's induction locals. `SEP` is its existing displacement map; the source identity used below is

\[
(b(i)).\mathrm{val}
=Y(i)-p(i)\,\mathrm{basis}(\mathrm{timeAxis}).
\]

`line (w :: v :: q)` gives `p(i) → +∞`. Consequently `p(i) ≥ d` eventually and `D(i) → +∞`. On that eventual set,

\[
(D(i):\mathbb R)=p(i)-d,
\]

and the complete displacement identity is

\[
\begin{aligned}
&(D(i):\mathbb R)\,\mathrm{basis}(\mathrm{timeAxis})
 +(b(i)).\mathrm{val}
 +(d:\mathbb R)\,\mathrm{basis}(\mathrm{timeAxis})\\
&\quad=(p(i)-d)\,\mathrm{basis}(\mathrm{timeAxis})
 +Y(i)-p(i)\,\mathrm{basis}(\mathrm{timeAxis})
 +d\,\mathrm{basis}(\mathrm{timeAxis})\\
&\quad=Y(i).
\end{aligned}
\]

The induction hypothesis makes `g(i)` positive eventually. For precisely this common eventual set, the word calculation is

\[
\begin{aligned}
f(i)
&=w.1.\mathrm{val}\mathbin{+\!+}\mathrm{carry}(Q(i))(-w.2(i))\\
&=w.1.\mathrm{val}\mathbin{+\!+}\mathrm{carry}(g(i))(Y(i))\\
&=\left(\mathrm{entering}\,hd\,
 \bigl(\mathrm{over}\,(\mathrm{travel}\,(\mathrm{door}(g(i)))\,(D(i)))\,(b(i))\bigr)
 \right).\mathrm{val}.
\end{aligned}
\]

The second line uses `-v.2(i) + Y(i) = -w.2(i)`. The third uses the displayed complete displacement identity and the definitions of `travel`, `over` and `entering`. Every operation translates or concatenates complete words in their original order; every original label is retained. The slab interface makes the final word positive. Thus the eventual positivity conclusion is proved along with the limit. [Exact anchored-word identity][moments] · [Slab concatenation interface][slabs] · [Source displacement map][lift]

## 4. The vector limit preserves the full ordered product

The induction hypothesis gives

\[
V.\mathrm{GNS.plant}(\mathrm{door}(g(i)))\longrightarrow l.
\]

Section 2 therefore gives

\[
V.\mathrm{flow.U}(b(i))
 \left(V.\mathrm{flow.E}(D(i))
 \bigl(V.\mathrm{GNS.plant}(\mathrm{door}(g(i)))\bigr)\right)
\longrightarrow V.\mathrm{flow.orth}(l).
\]

The source slab operator `P.place d w.1.val` is bounded and therefore continuous. Apply it to this limit. The exact word identity from Section 3, `V.atBirth`, `V.across` and `P.reads hd` identify its eventual left side with `V.GNS.plant (door (f i))`. Hence

\[
V.\mathrm{GNS.plant}(\mathrm{door}(f(i)))
\longrightarrow P.\mathrm{place}(d,w.1.\mathrm{val})
 \bigl(V.\mathrm{flow.orth}(l)\bigr).
\]

The original `Ground.squeezed` identity identifies `V.flow.orth l` with the underlying Hilbert vector of

\[
\bigl(\mathrm{starU}\,P\,((v::q).\mathrm{map}\,\mathrm{Prod.fst})\bigr).\mathrm{val}(V.\mathrm{omega0}).
\]

`Ground.standing` then identifies the right side above with `X P` of the first whole word applied to that exact ordered product. The complete induction conclusion is

\[
\boxed{\displaystyle
\lim_{i\to\infty}V.\mathrm{GNS.plant}(\mathrm{door}(f(i)))
=X\,P\,\langle w.1.\mathrm{val},hw\rangle
 \left((\mathrm{starU}\,P\,(q.\mathrm{map}\,\mathrm{Prod.fst})).\mathrm{val}(V.\mathrm{omega0})\right),}
\]

with `q` here the entire tail in the statement of `future_train`. The proof has not replaced that product by separate scalar expectations. [Vector induction][moments] · [Exact source operator identifications][compress]

## 5. Pair with the actual empty-word vector

The source's `inside` first treats the empty train. The hierarchy's empty-word normalization and `nil_norm` give

\[
S.\mathrm{expect}([])=1
=\langle V.\mathrm{omega0},V.\mathrm{omega0}\rangle.
\]

For a nonempty positive-word train, eventual positivity of its anchored `f(i)` implies eventual distinctness of `all q i`, by translating back. Translation invariance and the chamber Gram identity give the exact scalar identity

\[
\begin{aligned}
S.\mathrm{expect}(\mathrm{all}\,q\,i)
&=S.\mathrm{expect}(f(i))\\
&=\left\langle
 V.\mathrm{GNS.plant}(\mathrm{air}\,\mathrm{timeAxis}),
 V.\mathrm{GNS.plant}(\mathrm{door}(f(i)))
 \right\rangle.
\end{aligned}
\]

Pairing the vector limit of Section 4 with this fixed empty-word vector is continuous. `V.omega0` is time-fixed, so the pairing rule from Section 1 leaves that inner product unchanged when `V.flow.orth` is applied to the right vector. `Ground.squeezed` identifies this right vector with the underlying vector of the same full `M`-word product. Thus the limit is exactly

\[
\left\langle V.\mathrm{omega0},
 (\mathrm{starU}\,P\,(q.\mathrm{map}\,\mathrm{Prod.fst})).\mathrm{val}(V.\mathrm{omega0})
\right\rangle.
\]

Thus `inside` proves eventual distinctness and this limit for every train of initially positive-time complete words. The only scalar pairing introduced is the original chamber's empty-word pairing. [Positive-train scalar limit][moments] · [Normalization and translations][schwinger]

## 6. Fixed placements cover arbitrary complete distinct words

The remaining source step is `arcs`. For each car `p`, `Spread.Resolution.place_exists p.1.property` chooses a single fixed shift putting its complete word into a positive slab. The source's `fix p` moves the word by this shift and subtracts the same shift from its displacement sequence. Consequently, for every `i`,

\[
\mathrm{carry}\,(\mathrm{fix}\,p).1.\mathrm{val}\,((\mathrm{fix}\,p).2(i))
=\mathrm{carry}\,p.1.\mathrm{val}\,(p.2(i)).
\]

The source's local `a,b` are the two fixed placement shifts for an earlier/later pair `p,s`. Their new time gap is exactly

\[
\begin{aligned}
&\bigl((s.2(i)-b)-(p.2(i)-a)\bigr)(\mathrm{timeAxis})\\
&\quad=(s.2(i)-p.2(i))(\mathrm{timeAxis})
 +a(\mathrm{timeAxis})-b(\mathrm{timeAxis})
 \longrightarrow+\infty.
\end{aligned}
\]

These shifts were selected once for the fixed complete words, before `i` varies. Therefore `line q` implies `line (q.map fix)`.

The pointwise word identity and the exact placement-independence identity give, respectively,

\[
\begin{aligned}
\mathrm{all}\,(q.\mathrm{map}\,\mathrm{fix})\,i
 &=\mathrm{all}\,q\,i,\\
\mathrm{starU}\,P\,((q.\mathrm{map}\,\mathrm{fix}).\mathrm{map}\,\mathrm{Prod.fst})
 &=\mathrm{starU}\,P\,(q.\mathrm{map}\,\mathrm{Prod.fst}).
\end{aligned}
\]

These are `fixes_y` and `fixes_star`; `fixes_M` supplies the operator equality in each ordered factor. Apply `inside` to `q.map fix` and substitute both exact identities. The result is the complete source theorem

\[
\boxed{\displaystyle
\begin{gathered}
\mathrm{line}\,q
\Longrightarrow
\mathrm{distinct}(\mathrm{all}\,q\,i)
\quad\text{eventually},\\
\lim_{i\to\infty}S.\mathrm{expect}(\mathrm{all}\,q\,i)
=\left\langle V.\mathrm{omega0},
 (\mathrm{starU}\,P\,(q.\mathrm{map}\,\mathrm{Prod.fst})).\mathrm{val}(V.\mathrm{omega0})
 \right\rangle.
\end{gathered}}
\]

This is `Ground.arcs`, with the full ordered product and every complete word retained. Its use in `Ground.alter` and the four-car exchange therefore precedes any assertion that `P.algebra` is commutative. [Exact final train theorem][moments] · [Placement supplier][mixture]

## 7. Remaining boundary and verification status

The norm estimate and the anchored-word induction above supply the mathematical content of the train limit. The original chamber realization, existence/bounds of the slab family, its whole-word reading law, and the rotation argument producing `Steady V` remain explicit suppliers. The construction of the source ground-space maps is retained rather than replaced. The argument gives strong convergence without a positive spectral-gap claim and without a rate uniform over arbitrary word lists.

This unit has not run a new Lean theorem. Its registry checks whole-file identity and exact declaration locations only. The unchanged official compiler replay and its required gates continue to have their separate status in `../replay/`.

[flow]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Flow.lean
[dynamics]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Dynamics.lean
[compress]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Compress.lean
[core]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Core.lean
[moments]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Moments.lean
[slabs]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Slabs.lean
[lift]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Heat/Lift.lean
[schwinger]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Schwinger.lean
[mixture]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Mixture.lean
