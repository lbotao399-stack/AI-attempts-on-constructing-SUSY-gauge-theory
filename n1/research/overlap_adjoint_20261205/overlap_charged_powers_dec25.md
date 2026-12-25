# The ultraviolet power of every fitted orientation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [linear (1)–(4)](overlap_division_linear_dec24.md)
and [inverse (1)–(7)](overlap_division_inverse_dec24.md)
with the paired choices through
**5b7a4c0d2cd5dafbd0df9beeb525cc998e7cee02**.
This estimate also applies on the neutral and
current spaces. It concerns powers of spacing,
leaving the actual matrices in the physical tests.

## 1. The part missed by the lowest slot degrees

Use $w=3,7/2$ separately. Keep as leading terms
of a column all its **short regular** entries
of degree at most two for $w=3$, and at most
one for $w=7/2$. Let $q_s$ be the largest norm
of the remaining part over roots and unit input
vectors at scale $s$, with the norm in inverse (2).
Use the given raw stencils at the bare level
with their first-step interpretation and $q_N=0$.
The remaining part has zero $P_w$ by definition.
Projection onto these degrees and support types
has norm at most one. Its subsequent transfer
therefore costs at most
$C_A L^{-w-1}q_{s+1}$ by linear (1).
The scalar entry is only tested after extraction
of its constant on short supports, also when
keeping only the leading terms.

The output of a leading entry on the principal
occurrence of linear §2, below the common length
cut and on the common good ball there, is itself
leading. In fact there are only opens or internal
contractions. The new support with the added
paths, guards and aligned ball has bounded cover
strictly below $m_L$ by that proof. All occurrences
outside this part, including mask restorations,
the other terms of both trees, the wave change
and the flagged bare stencil, have total cost
at most $\epsilon(x_s)$ times the input bound,
with $\sup_{u\ge x}\epsilon(u)\to0$ at fixed $L,h$.
This is the small error in linear §2 **before**
estimating the principal flat term. There is
no fixed $1/L$ leakage here. The average of
the children does not increase this cost.
For $3/4\le H_\tau\le5/4$, inverse (2) then gives
$$
          q_s\le (2C_A/L)q_{s+1}+C_{L,h}\epsilon(x_s).
$$
Take $2 C_A/L\le1/2$. Thus $q_s$ tends to zero
as $s$ increases, uniformly in the depth $N\ge s$
and period. All winding supports have been
retained in the estimate.

## 2. Exact leading action on the reading

For a leading input $G$ at one root,
$$
        L^w P_w T_sG=H_\tau P_wG+E_s(G),\qquad
                 \|E_s(G)\|\le \epsilon'(x_s)\|G\|,
               \qquad\lim_{x\to\infty}\epsilon'(x)=0.               \tag{1}
$$
At bare entry use its prescribed reading.
Here the error is for the **reading**, not
for the full transfer in the output norm.
We give the distinctions from the fixed $1/L$
estimate of linear (1).

At the identity coarse field the deterministic
fine logarithm is zero on the flat lift. In the
guarded stationary replacement its tail at the
length cut is bounded as in linear §3. In units
$t=\tau(x_{s+1})$ the fine gauge fluctuation
on the inner Gaussian range of linear §4
has cost at most
$$
          C_{L,h}(1+b)^C(t+S_{x_{s+1}}^{-1}).
$$
Indeed the deterministic part of (4) there
is applied to zero and the Gaussian coordinates
are bounded by a fixed power of $1+b$ on this
range. Here $b=b(x_s)$ is the cover width.
The bound tends to zero, since $b$ grows only
quadratically in the logarithm. The same
error estimate holds for the change of the
first sensitivity from the stationary linear
response. The radial segment and derivative
bounds in linear §4 let us replace the input
value and first derivative there by those at
zero, using at most two derivatives of the
input. The end replacement and extra path
transports cost $C_{L,h}(1+b)^C t$ with the
adjacent threshold ratio bounded. On the outer
Gaussian range use the moment bound of linear
§4. The interior profile has mass tending to
one on each of these short lists: the omitted
coordinates above the inner cut have Gaussian
tail, and a missing default or a companion has
the vanishing guard bound of
[components §§3–5](overlap_occupied_components_dec24.md).
The marginal is normalized, its positive
derivatives at these scales have the small
bound of [inherited §2](overlap_occupied_inherited_dec24.md),
and the tree tags have mass one. These are
uniform estimates relative to the input
coefficient costs, summed with their original
support weights.

For the even reading, two open slots are
necessary. Complete the flat sums as in
linear §3, with error bounded by
$C_{L,h}(1+b)^C e^{-c_L b}$ in these units.
A constant output test gives exactly
$L^{-3/2}$ times the corresponding constant
band test at **each** fine position. This
uses zero coarse momentum in [ends (5)–(6)](overlap_occupied_ends_dec24.md),
blob **3c27ff60b3809220492baf75556549295d15ff1b**,
with the four-box auxiliary column. All nonprincipal
aliases vanish there, on both the particle and
hole ends. Take the ordered product of the two
values. In particular no estimate replacing
both positions by the anchor is needed. The
scalar input cannot give a two-slot reading
on this occurrence.

For the odd reading the undifferentiated flat
coefficient vanishes. The derivative on a
kernel or on the marginal thus has zero
leading term. The stationary linear response
to the affine coarse test, in the fine units,
has curl $L^{-2}(t'/t)$ times the original
one by the affine calculation of linear §4.
More explicitly, evaluating this response
on a linear potential differentiates its
Fourier multiplier once at zero. The principal
alias gives the scaled linear potential and
a constant. The other aliases vanish through
first order. The tested direction on the
lift differs at most by a gradient, besides
the length tail and the errors just estimated.
The gradient gives zero on the first derivative
at identity. Again the open end gives the
constant test at **every** position. Hence
the multiplier is exactly $L^{-7/2}t'/t$ on
the leading derivative. This proves (1) for
both degrees at fixed $L,h$.

## 3. The power bound

The leading input from each column of $U_{s+1}$
has its full reading. The part omitted in §1
contributes at most $C_A q_{s+1}/L$ in the
scaled reading. Since $t'/t\to1$, (1) and
inverse (1) imply
$$
           \lim_{s\to\infty}
             \sup_{\substack{N>s,\ d\\\mathrm{depths,\ periods}}}
                       \|L^w M_s-1\|=0 .                           \tag{2}
$$
Consequently for **each** $\varepsilon>0$
on the same history there is $A_\varepsilon<\infty$
such that
$$
 \boxed{\displaystyle
   A_\varepsilon^{-1} L^{(w-\varepsilon)(t-s)}\|v\|
       \le\|C_{t,s}v\|\le
     A_\varepsilon L^{(w+\varepsilon)(t-s)}\|v\| .}                 \tag{3}
$$
Beyond a fixed level both the scaled factor
and its inverse have norm at most $L^\varepsilon$
by (2). Bound the finitely many earlier factors
in either direction by two using inverse §1.
Use the actual order of all matrices. This
gives (3), including arbitrary terminal
depth and period. In particular the positive
per-site factor in [measures (1)](overlap_charged_measures_dec25.md)
lies between $c_\varepsilon a^{1+\varepsilon}$
and $C_\varepsilon a^{1-\varepsilon}$. The
analogous power on a current in stencil units
is $1/2$. Estimate (3) leaves any logarithmic
dependence of the orientations in place.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
