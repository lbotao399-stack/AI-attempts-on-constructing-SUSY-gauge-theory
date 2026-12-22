# Entropy of an interior thermal interval given the whole exterior

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18 at D01 and
D02. Human operator Li Botao. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. Input main **0bdbb17b2f2852ab1e1d8b6226268bb7ba6fa6fe**.

## 1. Original laws and claim

Use [the November half overlap and the full top law (1),(3)](overlap_winding_law_dec22.md)
at **5f0d3397b8e6d29bf49c4e00fe03c746275aaed1**.
Keep $N=32b$, $b=3^i$, $V=N^4$, $A=N^3$, $\beta/\log N$ in a
compact positive interval, $\ell=1+\log\beta$, $s=\ell^{33}\beta^{-3/2}$,
the smooth gauge product, periodic links and spatial spin, antiperiodic
time spin and one positive adjoint Majorana power. The top uses the
**fixed** original grid. For $D_m=m+(1-m)D$ take $p_m=|\det D_m|^{1/2}$,
$Z_m=\int p_m\,d\mu_\beta$ and the probability
$d\mathbb P_m=p_m\,d\mu_\beta/Z_m$. Write $\mathbb P_{\rm g}$
for normalized pure gauge. Set $m=e^{-N^2}$ in the comparisons
below. The observables remain at mass zero.

Allow any probability $P$ on the same links satisfying
$$
 D_{\rm KL}(P\Vert\mathbb P_{\rm g})\le C V s,\qquad
     \log\left\|\frac{dP}{d\mathbb P_m}\right\|_\infty=o(A).          \tag{1}
$$
Here $D_{\rm KL}$ is relative entropy, the integral of the log
density ratio against its first probability. Conditional relative
entropies are averaged over the conditioning marginal of the
first probability. No invariance of $P$ is assumed. The class
includes both $\mathbb P_0$ and $\mathbb P_b^{\rm top}$, even
after conditioning either on any events of probability
$\ge e^{-o(A)}$. Indeed their second moments relative to pure
gauge cost $e^{CVs}$ by winding law (3) and its rank-zero version.
Divide by the square of the event probability and use Jensen,
since $A=o(Vs)$. By [terminal vacuum (1)](overlap_terminal_vacuum_dec20.md)
**7364b738aed19fef986c0b98aaad86c6a37ebf0b**,
$\log(Z_m/Z_0)=o(A)$. Also $p_0\le p_m$, and by the rank bound
in winding law §2 and $|D_m|\ge m$,
$T_b\le C_r m^{-r/2} p_m$ for $r=12\cdot32^4$ fixed. The normalization
in that proof gives the second bound in (1) since $rN^2=o(A)$.
This comparison retains the sectors with $p_0=0$.

Let $L$ be an integer with $L\ge4$, $L s\to0$. Use an offset
$j$ modulo $N$ and the interval of slices $j,\ldots,j+L-1$.
Write $X_j$ for all temporal links internal to this interval and
all spatial links except on its two end slices, taking only the
interior spatial slices. Let $X_j^c$ be every other link.
Given any fixed $0<\epsilon<1$ and any sets of offsets of
cardinality at least $\epsilon N$, we prove the following.

For any $0<\eta<1/2$, one can choose an offset from that set and
condition $P$ on an event of probability $\ge1-\eta$ on the
augmented gauge space of §3. The resulting link marginal $P'$
satisfies
$$
 \boxed{\displaystyle
  D_{\rm KL}\big(P'(X_j\mid X_j^c)\,\Vert\,
               \mathbb P_{\rm g}(X_j\mid X_j^c)\big)=o(A).}         \tag{2}
$$
The estimate is for fixed $\epsilon,\eta$. One may also require
under $P'$ that the expected sum of the deficits
$E_f=1-\operatorname{Tr}U_f/2$ of all temporal plaquettes
meeting internal time bonds be at most $C_{\epsilon,\eta} A L/\beta$.
In particular the full one-power massless and top laws are within
$\eta$ in total variation of the corresponding laws used in (2).
The conditioning is used for estimates and will be removed.

## 2. Transfer of the bounds at a random cut

We detail why the two-end estimates still have high probability
with the change of law (1). A small exceptional probability in the
vacuum alone would not suffice. Average $P$ over time translations
and their time reversals, denoting the result by $\overline P$.
The two reference measures in (1) have these symmetries (spin
seams are restored by site signs). The density bound in (1)
persists. Only *averages over offsets* below use this symmetrization.

Use the variables $b_{Y,m},W_{Y,m},h_{Y,m},a_Y,J_{k,m}$
of [frequency gauge §1](overlap_frequency_gauge_dec20.md)
**6adf108c042cc052a19ed553603b55a8ad7bddd9** for a consecutive
interval $Y$ of length $2\le k\le N/2$. Thus $b_{Y,m}$ is the
doubled sign block, $W_{Y,m}$ its boundary response,
$h_{Y,m}$ its trace norm weighted at half-integer frequency $v$
by $(1+|v|)^{1/8}$, $a_Y$ the sum of $\beta E_f$ on the two
end spatial slices and $J_{k,m}$ the damped open integral.
For $S_Y$ sum the positive logarithms of the inverse least spatial
adjoint Laplacian eigenvalues over its slices.
[Offsets (1)–(3)](overlap_frequency_offsets_dec20.md)
**1c89c107c65c9c22d6059a3a4c4d36904e2ff498** give
$$
 \begin{aligned}
 \mathbb E_{\overline P}
     [\log(1/p_m)+\tfrac\beta2\sum_{f\ {\rm faces}}E_f]&\le CV,\\
 \mathbb E_{\overline P}S_Y&\le Ck(1+\log N),\\
 \mathbb E_{\overline P}\big[a_Y+\|W_{Y,m}\|_1\big]&\le CA .
 \end{aligned}                                                       \tag{3}
$$
Indeed the exponential moment in offsets §1 gains only $e^{o(A)}$
by (1). The same is true of the Haar calculation for
$\exp(c A S_{\rm full})$ there. Use Jensen and translation for
the first two bounds and for $a_Y$. The trace bound follows
from the **deterministic** translated sum in offsets (3) and the
first line above.

Here is the corresponding check on the weighted trace. In
[frequency pressure (1)–(5)](overlap_frequency_pressure_dec20.md)
**ed6e7df5b850697aaecec80d16a67afe2ebe76d0**
the actual shifted partition and every $J_{k,m}$ already have
log errors $O(A)$ about the same time pressure. For a partition
into at most five permitted intervals $I$ put
$R=\log(\prod_I\sqrt{p_{II,m}}/p_m)$ with $II$ the thermal
reflection double. The first exponential estimate of (2) there
and (1) above give, with its fixed damping $\eta_0$,
$$
 \log\mathbb E_{\overline P}\exp\!\left[
   R-\eta_0\sum_{I\ {\rm pieces}}(h_{I,m}+a_I)\right]\le C A .
$$
The deterministic lower bound $R\ge-C\sum_I\|W_{I,m}\|_1$ and
(3) now give
$-CA\le\mathbb E_{\overline P}R\le CA(1+H_*)$, where
$H_*=\sup_Y A^{-1}\mathbb E_{\overline P} h_{Y,m}$ is finite
at each positive mass and finite $N$ by the fixed-mass Fourier tail.
For the join cost $L(Y,d)$ of
[trim (1)–(3)](overlap_frequency_trim_dec20.md)
**614be9bb40d4b6baddbd866cc040cc10d29c203a**
use the two partitions before and after cutting the two ends
of length $d$, keeping the complement the same. The exact cost
is twice the difference of the two $R$'s plus the specified sum
of unweighted trace norms times a constant. When the cut does
not fit there is only the trace cost. Thus
$\mathbb E_{\overline P}L(Y,d)\le CA(1+H_*)$.
The pointwise rank and norm argument in trim, followed by the
dyadic summation in frequency pressure §3, gives
$$
 H_*\le C+C\sum_{\substack{d=2,4,8,\ldots\\{\rm dyadic\ depths}}}
      \sqrt d\min(1,(1+H_*)/d)\le C'\sqrt{1+H_*}.
$$
Consequently $\mathbb E_{\overline P}L(Y,d)\le CA$ at every
depth and length in these estimates. This argument has used
no factorization of $P$.

## 3. Conditional mutual information across a diameter

For each pair of opposite temporal cuts $a,a+N/2$, with cut
$a$ on the links ending at slice $a$, keep both original crossing
arrays. At fixed arrays use the endpoint frame rotations of
[link §1](overlap_cut_observation_dec19.md)
**66ca637c4eab74937350463fd525c0fa8fca2171** to make both
crossings identity in the integrand of the reference law. This
is an invertible change of the *other* links for each fixed array,
acting separately in the two halves. On the two ends use the
exact common bump and Gaussian variables $\xi_a$ of
[mixture (2)–(3)](overlap_frequency_mixture_dec20.md)
**9c4dfc1ba6b42d11ebd8d5366fe515c6ab540f6c**.
In unrotated variables their conditional law at fixed links
depends only on the two crossing arrays and the spatial links
on their four adjacent slices. This follows directly from the
product of the two half factors divided by the crossing weight.
Use that same conditional law under $P$ and pure gauge.
When multiple diameters are used, sample these auxiliary arrays
independently given the original links, once per distinct diameter.
The density comparison (1) is unchanged. The symmetry of $P$
under endpoint gauge changes is **not** needed: keep the
crossing variables with the conditional disintegration.

Write $B_a$ for the crossing links at this diameter together
with $\xi_a$. Let $Y,Z$ be the two disjoint lists of links
internal to the two halves, including all spatial links.
There is a good event $\mathcal G_a$ such that the average over
$a$ of $P(\mathcal G_a^c)$ is arbitrarily small, and for
**every** event $G\subset\mathcal G_a$ of probability bounded
below by a fixed positive constant,
$$
                    I_{P(\cdot\mid G)}(Y:Z\mid B_a)=o(A).           \tag{4}
$$
Here conditional mutual information $I$ means conditional relative
entropy of the joint law to the product of its two conditional
marginals, averaged over the conditioning variables. Other
auxiliaries are marginalized in (4).

To see the retention, take exactly the two half tests (4) of
[terminal ends §§1–2](overlap_terminal_ends_dec20.md)
**602a60a8066fe961f4fb0657d1f12b58acdb609c** with
$\tau=\beta^{-1/8}$ and depth $\lceil\tau^{-5}\rceil$.
They apply to the *comparison mass* $m$. Choose their constants
$L_0$ and then the cost cap multiplier large enough. Here are
the inputs under the averaged law. The unweighted bounds and
slice costs follow from (3). The expectation of the trace tail
beyond $J_l=\lceil C_2l(1+\log l)\rceil$ is at most $CA/l$
by the deterministic bound immediately before terminal ends
(3)'s dyadic summation, using the preceding join estimates.
On $S_Y\le L_0 N(1+\log N)$ the remaining Fourier tail past
$J_N$ is bounded there by $CA$. Therefore the expected trace
weighted by $(1+|v|)^{3/4}$ on this slice event costs $C_{L_0}A$
since $\sum_{l\ {\rm dyadic}}l^{-1/4}(1+\log l)^{3/4}<\infty$.
The weighted face sums in the end tests use the first line of
(3) by translation. For each short piece the dyadic face cost
of [singular bands §3](overlap_terminal_bands_dec20.md)
**6c8acb409fdd56376c35e88647a5fb497e8b85b9**
has mean at most
$A+CA\tau^{-3}\beta^{-1}(\lceil\tau^{-5}\rceil+\tau^{-2})\le CA$.
The Gaussian displacement term has expectation bounded by
$6A$ plus a constant times the expected $\beta$-weighted
crossing deficits by mixture (2). All these estimates concern
averages of the actual offsets under $P$: the preceding internal
costs are gauge invariant, and either orientation can be used
since the estimates were applied to the uniform translates
and both reversals. For a nonnegative cost the one-orientation
average is at most twice the averaged bound. Markov's inequality
gives the claimed small failure average.

For (4) let $Q_a$ be the probability obtained on $(B_a,Y,Z)$
by restricting both halves to these good sets and replacing
$p_{YZ,m}$ by $\sqrt{p_{YY,m}p_{ZZ,m}}$ in the joint unnormalized
reference. In the rotated frames, given $B_a$, this has two
independent halves with the same law after reflection. All
allowed joins are admitted by the common bump variable. By
[terminal relative (1)](overlap_terminal_relative_dec20.md)
**0b96bf3aa0a8a54d73a1cd80a6b90e7b48048398**,
$$
 K_{YZ}=\frac{p_{YZ,m}}{\sqrt{p_{YY,m}p_{ZZ,m}}}
      \le e^{C A\tau^3},\qquad
 \mathbb E_{Q_a}(K_{YZ}\mid B_a)
      \ge e^{-C A\tau^3(1+\log(1/\tau))}.
$$
Constants can depend on the fixed retention caps. This is the
same application as terminal vacuum §1, now comparing at one
mass. In particular the total unnormalized replacement integral
is at most $e^{o(A)}$ times the **unrestricted** reference
partition by integrating the second inequality. Nonempty events
in (4) ensure positive replacement mass. On $\mathcal G_a$
the first inequality, (1) and the factor $1/P(G)$ show that
the conditional law projected onto $(B_a,Y,Z)$ has density
at most $e^{o(A)}$ relative to $Q_a$. This holds even if $G$
uses other variables. Relative entropy to any conditionally
independent law dominates the conditional mutual information
by the chain rule. Independence is preserved under the separate
frame changes at fixed $B_a$. This proves (4).

## 4. Paying for the entire exterior

The cuts for (4) can be chosen **after** assigning the order in
the entropy chain rule. At starting slice $h$ take
$M=\lfloor N/(3L)\rfloor$ adjacent intervals of $L$ slices each,
with starts $j=h+iL$, $0\le i<M$, in their circular order from
$h$. All fit in less than one half. The complement of the union
of their $X_j$'s contains all the end spatial slices, the links
between intervals and the rest of the circle. Given that
complement, pure gauge makes the $X_j$'s independent. A
plaquette meeting $X_j$ uses no links from any other $X$.
Write $q_j$ for its pure conditional kernel, which depends
on the complement alone. For the chosen $j$ let $W$ consist of
the complement and all earlier $X$'s, and $F$ of all later
$X$'s. Thus $X_j^c=(W,F)$. Put
$$
 d_{h,i}=D_{\rm KL}\big(P(W,X_j)\Vert P(W)q_j\big),\qquad
 \sum_{\substack{0\le i<M\\{\rm intervals}}}d_{h,i}
       \le D_{\rm KL}(P\Vert\mathbb P_{\rm g}) .
                                                                    \tag{5}
$$
This is the chain rule with a nonnegative initial term dropped.
Averaging over the $NM$ choices of $(h,i)$ gives at most
$C A Ls=o(A)$. In that average $j$ and $a=j+L$ separately
are uniform. The mean of the expected temporal face cost per
interval is $O(AL/\beta)$ by (3).

Choose the caps in §3 to give mean failure at most
$\epsilon\eta/4$. By Markov applied to the three preceding
averages one can choose $(h,i)$ with $j$ in the prescribed set,
$P(\mathcal G_a)\ge1-\eta$, $d_{h,i}\le C A Ls/\epsilon$ and
expected temporal face cost at most $C AL/(\epsilon\beta)$.
For example take eight times the mean divided by $\epsilon$
in the last two choices. Write $P'$ also for the augmented
probability given $\mathcal G_a$. The face bound persists
with the factor $1/(1-\eta)$.

At this cut the crossing links and all four adjacent spatial
slices are in $W$. Thus under $P$ the kernel for $\xi_a$
depends only on $W$, including when there are later intervals.
Adding $B_a$ to $W$ leaves $d_{h,i}$ unchanged. Under $P'$,
$$
 D_{\rm KL}\big(P'(W,B_a,X_j)\Vert P'(W,B_a)q_j\big)
                  \le \frac{d_{h,i}+\log 2}{1-\eta}.              \tag{6}
$$
Indeed adjoin the binary event label to the predictor $(W,B_a)$.
The conditional entropy cost increases by its conditional
mutual information with $X_j$, bounded by $\log 2$. Both new
terms are nonnegative, giving (6). This avoids assuming that
the retained event is determined by the exterior.

Now $X_j$ is wholly on one side of the diameter, $F$ wholly
on the other. At fixed $B_a$, $W$ splits into the remaining
links on the two sides and the already fixed crossing links.
Expand (4) by first exposing the part of $W$ in each side.
Nonnegativity of the other conditional mutual informations
gives
$$
               I_{P'}(X_j:F\mid W,B_a)\le I_{P'}(Y:Z\mid B_a).
$$
Adding $F$ to the predictor in (6) therefore costs $o(A)$.
Dropping the auxiliary variables can only decrease this
conditional relative entropy since $q_j$ still depends on
the retained exterior. This proves (2). In fact a fraction
at least $1-\epsilon$ of the offsets admit the assertion
with the indicated constants, by the same counting. Only
one diameter and its own event are needed per chosen offset.


This estimate concerns a growing interval with the full exterior
held fixed. The next application will use $L/\beta\to\infty$
at the same time as $Ls\to0$. The result does not bound a
terminal inverse or the physical normalized source hierarchy.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
