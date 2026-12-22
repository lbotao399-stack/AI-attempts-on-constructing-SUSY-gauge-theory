# Straight thermal products under the interacting massless and terminal laws

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. Input main **0bdbb17b2f2852ab1e1d8b6226268bb7ba6fa6fe**.
Use [short interval (1)–(6)](overlap_short_slab_entropy_dec22.md)
**a8c3a2b28e44257ec2f4920fc131b627f34aad5e** with all its
measure, spin and scale conventions. This result concerns original
**straight** products. There are no auxiliary paths.

## 1. A conditional product estimate

Write $A=N^3$ for the spatial volume. Take the original
$P=\mathbb P_0$ or $P=\mathbb P_b^{\rm top}$ or any sequence
satisfying short interval (1). Allow a discrete observable $R$
of the entire field with Shannon entropy $H_P(R)=o(A)$ in nats.
At $d$ distinct spatial positions choose parallel positive
time lines, with $d$ fixed but the positions allowed to depend
on $N$. Use each common spatial translation $x$ for these
positions and keep the same $P$ and $R$ throughout. At each
translated position, take the ordered fundamental products
along the same $n$ disjoint time intervals of bonds of lengths
at least $\epsilon N$, with fixed $n$ and $\epsilon>0$. They may
tile the whole circle. Denote these $dn$ products by $U_x$.
Let $W$ be the full spatial links on any bounded number of
prescribed time slices, including for example all the end
slices. Use $dg$ for probability Haar on $SU(2)$, and
$\|\cdot\|_{\rm TV}$ for supremum over events. Then
$$
 \boxed{\displaystyle
 \frac1A\sum_{\substack{x\\{\rm spatial\ translations}}}
 \big\|P(U_x,W,R)-dg^{\otimes dn}P(W,R)\big\|_{\rm TV}
                      \longrightarrow0.}                           \tag{1}
$$
The average is **outside** the norm. This permits different
bounded tests for different $x$, with simultaneous access to the
spatial data and $R$. The proof will permit additional information
in $W$ if it avoids a common growing interval inside each
measured time segment.

In particular for $P=\mathbb P_0$ and no $R$ the result holds
for **every prescribed** set of these positions. The time
products then become independent of all the observed spatial
slices in total variation, even for adjacent spatial lines.
Spatial translation of $W$ is a bijection and the vacuum is
translation invariant, so every summand agrees. One can also
keep any translation-invariant $R$. A generally positioned
terminal top at its **fixed** original grid has no such
one-site translation hypothesis. Equation (1) for that law
applies to all but a vanishing fraction of translations at
each fixed tolerance. It does not move the grid in its density.

## 2. Uniform contraction on a single bond

At one time bond with the other links fixed, pure gauge uses
six staple centers $v_i$ on the unit quaternion sphere, a
Wilson factor $\exp(\beta\sum_{i\ {\rm staples}}v_i\cdot v)$
and six convolution collars from [gauge weight §1](gauge_weight.md)
**b48862a87ad76d1e70707bb647f582671a73238f**. Say that this
conditional law is good if the centers are within a sufficiently
small fixed chord $\delta$ of a common unit quaternion. This
test does not use the value $v$ of the bond. The length of
their sum then lies in $[3,6]$ and its unit direction $v_0$
is within $3\delta$ of every center, by comparing the mean
with the common point. After division by its peak, the Wilson
factor is
$$
       \exp\left(-\tfrac\beta2
             \left|\sum_{i\ {\rm staples}}v_i\right|\,|v-v_0|^2\right).
$$
Every collar is bounded above. Fix $\delta$ so that they are
bounded below by a positive constant on the angular ball of
radius $\rho=\beta^{-1/2}$ about $v_0$ for all large $\beta$,
using $w(1)>0$ and continuity. Integration in polar angle with
radial Haar law $2\sin^2 t\,dt/\pi$ gives upper and lower
bounds $C\rho^3,c\rho^3$ for the resulting integral. The
conditional density is at most $C\rho^{-3}$ and dominates a
fixed positive fraction of uniform probability on that ball.

For completeness let $k\ge1$ label the irreducible unitary
representation of dimension $k+1$. The Fourier transform of
the uniform ball at identity is the scalar mean of
$$
 u_k(t)=\frac{\sin((k+1)t)}{(k+1)\sin t}
       =\frac1{k+1}\sum_{\substack{0\le j\le k\\{\rm weights}}}
                                     \cos((k-2j)t).
$$
The ball at $v_0$ introduces a unitary factor only. For
$k\rho\le8$ restrict to $\rho/32\le t\le\rho/16$, of mass
bounded below in the ball. There all cosines are positive and
$1-\cos((k-2j)t)\ge (k-2j)^2t^2/4$.
Their mean squared weight is $k(k+2)/3$. On the remaining
ball $|u_k|\le1$. Thus the absolute value of the mean is at
most $1-c\rho^2$. For $k\rho>8$ it is bounded by
$$
 \frac{\int_0^\rho\sin t\,dt}
      {(k+1)\int_0^\rho\sin^2 t\,dt}
 \le\frac{54}{25(k+1)\rho}<\tfrac12
$$
using $5t/6\le\sin t\le t$ for $0\le t\le1$.
The remaining probability in the minorization is a contraction.
Every good bond therefore has all nontrivial Fourier matrices
of norm at most $1-c/\beta$.

For an ordered product of independent bonds, with arbitrary
fixed interleaved group elements, suppose $q\ge1$ bonds are
good. Reserve the density of one good bond, whose squared
$L^2(dg)$ norm is bounded by $C\rho^{-3}$ by the supremum
bound. Plancherel on $SU(2)$, multiplying by the other
Fourier matrices on their actual sides and removing the
trivial representation, bounds total variation from Haar by
$$
             C\beta^{3/4}e^{-c(q-1)/\beta}.                        \tag{2}
$$
Nothing is assumed about the Fourier decay of a bad bond.

## 3. Restoring the complete law

Choose $L=\lceil\beta(1+\log\beta)^2\rceil$, so $Ls\to0$ for
$s=(1+\log\beta)^{33}\beta^{-3/2}$. First take one of the
$n$ segments. A positive fraction of starts put all $L$ slices
inside it, avoiding the prescribed spatial slices. Use short
interval (2) at one such start for any fixed $0<\eta<1/2$,
with its retained $P'$ and expected temporal face bound.
Among the $L-1$ internal time layers free exactly the time
bonds at spatial sites whose coordinate sum has the parity
of the time layer. The even spatial period gives a proper
two-coloring, so each temporal face uses at most one free
link. Call the array of free links $B$ and its complete
link complement $D_{\rm ext}$. The chain rule applied with the
other interior links first gives
$$
 D_{\rm KL}\big(P'(B\mid D_{\rm ext},R)\Vert
                  \mathbb P_{\rm g}(B\mid D_{\rm ext})\big)
                 \le o(A)+H_{P'}(R)=o(A).                          \tag{3}
$$
Here conditional relative entropy is averaged under $P'$ as
in short interval (1). The additional cost is the conditional
mutual information of $B$ and $R$. The original entropy of
$R$ bounds $(1-\eta)H_{P'}(R)$ by conditioning on the binary
retention label, including when this label uses the auxiliary
variables. The reference in (3) is exactly a product over
free bonds. Every staple center is fixed by $D_{\rm ext}$.

Group the free bonds by spatial position. For each translate
$x$ let $D_x$ denote the conditional relative entropy as in
(3) on its $d$ groups alone. Order all $A$ groups once. In
the chain rule for $D_x$ each group is predicted from only
the preceding groups in its subset. Giving it all preceding
groups can only increase the cost, since the reference is
fixed by $D_{\rm ext}$. Each position occurs $d$ times. Thus
$$
 \sum_{\substack{x\\{\rm spatial\ translations}}}D_x\le d\,o(A),
 \qquad
 \frac1A\sum_{\substack{x\\{\rm spatial\ translations}}}
                           \sqrt{D_x/2}=o(1).                       \tag{4}
$$
Pinsker and projection give the second bound as the average
price for using the conditional pure products while retaining
$(D_{\rm ext},R)$.

Each position has at least $(L-2)/2$ free bonds. At a bad one,
one of the six actual incident chords is larger than $\delta$,
since otherwise the actual link would be a common center.
Its deficit exceeds $\delta^2/2$. By the conditional-interval
face estimate the expected number of bad bonds under $P'$ is
at most $C_\eta AL/\beta$. Goodness is exterior measurable.
The expected fraction of translates containing any position
with fewer than $L/8$ good bonds is at most $C_{\eta,d}/\beta$.
On the rest use (2) and independence across positions. The
average variation for replacing the $d$ products in this
segment by fresh independent Haar, jointly with all of
$(D_{\rm ext},R)$, is bounded by
$$
        o(1)+C_{\eta,d}/\beta+C d\beta^{3/4}e^{-c L/\beta}=o(1).
$$
This includes ordered products with arbitrary unselected
portions outside the free layers. Returning to $P$ costs
at most $2\eta$ by contraction of total variation on each side.
Let $N$ grow and then let $\eta$ decrease to zero.

The other segments and $W$ are functions of $D_{\rm ext}$.
Apply the resulting single-segment estimate separately for
each segment under the original $P$, projecting away already
replaced coordinates. Tensoring with fresh independent Haar
does not increase the errors. The sum of the fixed $n$ errors
proves (1), without an intersection of retention events.
The same proof permits extra link data avoiding a region of
admissible starts of positive density in each measured segment.

## 4. A consequence at the original terminal spacing

Take $n=32$, $b=3^i$, $N=32b$. Fix the $32^3$ spatial positions
of a given terminal grid and its $32$ temporal intervals of
length $b$. For the original massless vacuum **all** the
straight temporal grid links converge jointly in total variation
to product Haar independently of the whole set of spatial
terminal-time slices. Multiplying the links in their original
order, or adjoining the straight spatial edge products as
functions of the spatial slices, preserves the error bound.
The actual spatial marginal is kept. No independence among the
spatial products has been assumed or proved by this argument.

For the complete terminal top law one can keep the bounded
least singular value $a_b$ of [winding gap §1](overlap_winding_gap_dec22.md)
at any precision whose log reciprocal is $o(A)$. Take, for
example, $R=(\lfloor N a_b\rfloor,\mathbf1_{\{a_b<1/684\}})$.
Its entropy is at most $\log(2N+2)$. Apply (1) with this
same $R$ for all translates. There are deterministic translations
at each cutoff for which the joint error tends to zero.
One can take a translation minimizing that error, without
observing a sampled field. On each such sequence the assertions
(1),(2),(5)–(7) of winding gap apply to any one of these
**straight** windings. Indeed the product of independent
Haar variables is Haar, and replacing $a_b$ by its lower mesh
point costs at most the modulus of continuity at $1/N$ in
continuous tests. The indicated event is preserved exactly.
The scalar flat gap and its derivative in that note are unchanged.

In particular with the folded angle $\Theta_b$ of a selected
straight line and the actual top law,
$$
 \begin{aligned}
 \mathbb P_b^{\rm top}(\pi/3\le\Theta_b\le2\pi/3)&\to1/3,\\
 \liminf_b\mathbb E_b^{\rm top}\big[
   \mathbf1_{[\pi/3,2\pi/3]}(\Theta_b)
                     |a_b-f_b(\Theta_b)|^2\big]
      &\ge\frac{\pi^2}{648\cdot130^2}.
 \end{aligned}                                                       \tag{5}
$$
Here $f_b$ is the exact flat least singular value, winding gap
(3). This excludes the small symmetric prediction budget on
these lines. It does not supply the upper bound on the one-sided
displacement, or identify a line in the particular fixed grid
defining $T_b$ as a good line for that top probability.
No uniform source ratio or continuum limit is inferred.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
