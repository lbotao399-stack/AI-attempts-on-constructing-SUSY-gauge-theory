# The original absolute-minor estimate allows a smaller kinetic threshold

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/normalization`.
Input `c8445b5a2f305f4a6599b312748db00fc878ce47`, PR 166,
Issue 149, task `cliff40-15`, original Wilson–Majorana B08/C14.

This note extracts a parameter freedom from the exact inherited proof.
It is used in the coordinating agent's larger negative-mass tube.
It gives no physical tuning or score claim. The entire original
Majorana source hierarchy and signed physical normalization remain.

## Statement

Retain `K=Re D_W(0)`, the original coupling `g`, real mass `m`, and all
coordinate Pfaffian minors of `CD_W(m)`. The notation `u`, `r`, `eta`
and the good event `G` is exactly the inherited notation. The
[input's compact Ward theorem, section 4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8445b5a2f305f4a6599b312748db00fc878ce47/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/sources/compact_ward_root.md)
fixes `u=g^2/146279772979200`. Its same proof gives the following
stronger range:

\[
\begin{gathered}
0<g\le1,\qquad |m|\le1/2592,\qquad
0<u\le\frac{g^2}{146279772979200},\\
N>2\lceil u^{-1/2}\rceil+2,\qquad
r=\frac1{1016064},\qquad
\eta=N^4e^{-r/u^2},\qquad G=\{K>uI\}.
\end{gathered}
\tag{1}
\]

In the absolute gauge law of **each** coordinate Pfaffian minor with
nonzero absolute integral,

\[
\Pr(G^c)\le\eta.
\tag{2}
\]

No probability law is assigned to an identically zero minor. Its
integrals are zero and it contributes zero in every subsequent
minor expansion. The estimate includes the vacuum coefficient, every
kernel-saturating degree and the constant top-source coefficient.

## Exact check of the inherited argument

The input proves that every coordinate minor, as a function of one
original compact link, has a representative of degree at most four
in the fundamental quaternion. This degree follows from the two
original spinor hopping rows and the full `SO(3)` cofactor identity;
it is independent of the mass and of the number of remaining
Grassmann coordinates. Its conditional angular estimate consequently
holds in each absolute-minor law separately.

For the same two-site-per-axis cube, the input's exact conditional
probability bound at internal kinetic energy `14u` is

\[
17\left[
\frac94\,256\,(12\cdot2^3)\,9^4\,225\,2^5\,14\,
\frac{u}{g^2}\right]^{16}
=17\left[36569943244800\frac{u}{g^2}\right]^{16}.
\tag{3}
\]

The displayed integer is exactly one quarter of
`146279772979200`. Thus every threshold in (1) gives

\[
17\left[36569943244800\frac{u}{g^2}\right]^{16}
\le\frac{17}{4^{16}}\le\frac r8,
\tag{4}
\]

where the last comparison is the exact integer inequality

\[
17\cdot8\cdot1016064=138184704
<4294967296=4^{16}.
\tag{5}
\]

The input's cap condition `14u<=1/(900*2^5)` follows throughout (1):
it is enough that `14*900*2^5<=146279772979200`, which holds by
direct integer comparison. Decreasing `u` preserves this condition.

Use exactly the input's box side `R=ceil(u^(-1/2))`. Its deterministic
localization statement says that a global kinetic eigenvalue at most
`u` forces at least `r R^4` rare microboxes among the same `R^4`
disjoint microboxes in a translated box. The period condition in (1)
is precisely the condition needed to place that box. Decreasing `u`
increases the box size; this is why that condition is retained rather
than silently inferred from the old threshold.

Let `l=ceil(r R^4)`, using the same integer as in the input proof.
Conditional iteration of (4), without independence of the physical
gauge fields, gives

\[
\binom{R^4}{l}(r/8)^l
\le(e/8)^l\le e^{-l}
\le e^{-rR^4}\le e^{-r/u^2}.
\tag{6}
\]

The second inequality uses `e^2<8`. Summing over the `N^4` translated
boxes proves (2). Every step applies separately to the entire
absolute law of each fixed minor. It does not condition the kinetic
matrix absolute value itself to be a polynomial and does not change
the original gauge measure used to normalize a physical observable.

## Consequence for the choice of the threshold

The equality choice in the old theorem is sufficient; it is not
mandatory. A chosen mass interval can use a smaller `u`, provided
the complete conditions (1) hold and `m+u>0` where an inverse is
used on `G`. For example the interval

\[
-\frac1{1000N(\log N)^{1/4}}\le m\le0
\tag{7}
\]

can take

\[
u=\frac1{500N(\log N)^{1/4}},\qquad
m+u\ge\frac1{1000N(\log N)^{1/4}},
\tag{8}
\]

whenever (1) is satisfied. On the original simultaneous family
`g_N^2=K_0/log N` with each fixed `K_0>0`, all these finite conditions
hold for every sufficiently large required period. For the local
threshold inequality this is exactly

\[
\frac{146279772979200(\log N)^{3/4}}{500N}\le K_0.
\tag{9}
\]

The right comparison is eventually satisfied because
`(log N)^(3/4)/N` tends to zero. The geometric condition follows
from `u^(-1/2)/N=sqrt(500)(log N)^(1/8)/sqrt(N)` tending to zero.
The fixed cap and `g<=1` follow as well. The source normalization
on (7) still needs the coordinating agent's full-rank Pfaffian
expansion and its entropy bound; this note supplies only their
valid rare-event input.

The wider-tube strategy and the tunable-threshold observation were
proposed by `/root/normalization`. The coordinating agent independently
developed its explicit finite constants and full-source estimate.
Review of the resulting theorem must therefore be attributed to a
different agent, with these contributions disclosed.
