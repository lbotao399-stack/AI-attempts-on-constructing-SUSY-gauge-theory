# Conditional sign reversal of the original Wilson point-probe rows

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 30, 2026.

Take the original point probe at the origin, the complete spatial sink sums at $t=N/3$ and $t\pm1$, $3\mid N$, $N\ge36$, and the original antiperiodic temporal gluino. Write $x$ for the fixed fundamental links in the [conditional forest theorem](../physical_period/conditional_angular_forest.md), including all temporal links, all spatial links on the five slices $-2,-1,0,1,2$, and on the slices needed for every sink clover. The remaining spatial links have their original Haar integrals. Write $Z_m(x)$ for the resulting signed vacuum density in the product Haar measure $dx$, and $R(x)$ for any of the six similarly integrated original rows divided by $Z_m(x)$ wherever positive. The forest theorem gives $Z_m(x)>0$ for every assignment at all sufficiently large cutoffs if $\beta/\log N$ tends to a finite positive limit and $-12/(25\beta)\le m\le0$. For $m>0$ accretivity gives strict positivity directly. Below, statements invoking the positive thermal $c_2(t)$ also require the original cap $|m|\le1/2592$. [Original sources and independent products](../../b08_actual_tuning_20261128/tuning/sources/original_condition.md) · [Positive-mass argument](../../b08_tuning_existence_20261128/sign/positive_endpoint_and_full_thermal_sign_obstruction.md)

## One spatial center change reverses every source leaf

Write $e_i$ for the unit step along lattice axis $i$, with time axis $0$. Multiply the links on the following twelve undirected bonds by the fundamental center element $-I$. An undirected bond and its reversed transport have the same sign. In the display $s,u$ independently run over $-1,+1$.

$$
 [0,s e_1],\quad [0,s e_2],\quad
 [u e_2,u e_2+s e_1],\quad
 [s e_0,s e_0+u e_3].
$$

Denote this involution by $F$. The four source leaves in each plane between $\{1,2\}$ and $\{0,3\}$ meet exactly one selected incident bond. The four leaves in plane $12$ meet two selected incident bonds and exactly one selected outer bond. Each leaf in plane $03$ meets exactly one selected outer bond. Thus all 24 oriented fundamental source leaves change sign. The full source clover in every plane reverses. Every sink leaf, temporal link, adjoint link, Wilson matrix, oriented Pfaffian and complementary Berezin cofactor retains its value. This includes singular Wilson matrices. In particular every complete point-probe row changes sign before integration. The claim also holds for an independently tagged origin in each history by translation of its own stencil. Taking an absolute value after deterministic spatial averaging requires a separate estimate. [Clover factors in the six rows](../README.md#integration-over-eight-incident-links)

Let $A$ be the plaquettes containing an odd number of these bonds. The counts in geometric plane order are

| Plane | $01$ | $02$ | $03$ | $12$ | $13$ | $23$ |
|---|---:|---:|---:|---:|---:|---:|
| Odd plaquettes | 12 | 4 | 8 | 8 | 20 | 12 |

For a direct count let $B_i$ be the positive-direction base sites of the selected links in direction $i$. They are
$$
 B_0=\varnothing,\quad
 B_1=\{0,-e_1\}+\{0,e_2,-e_2\},\quad B_2=\{0,-e_2\},\quad
 B_3=\{e_0,-e_0\}+\{0,-e_3\}.
$$
Here addition of sets takes every pairwise sum. In plane $ij$ the set of bases is the symmetric difference of $B_i,B_i-e_j,B_j,B_j-e_i$, giving the table and $|A|=64$. All its plaquette transports use fixed links. For $h_p(x)=\tfrac12\operatorname{tr}_{\mathbf2}U_p$ and $H(x)=\sum_{p\in A\ {\rm plaquettes}}h_p(x)$ the **original** Wilson weight ratio is $e^{-2\beta H(x)}$, independent of every unobserved link. Division after that remaining Haar integral therefore gives

$$
 Z_m(Fx)=e^{-2\beta H(x)}Z_m(x),\qquad
 H(Fx)=-H(x),\qquad R(Fx)=-R(x).
 \tag{1}
$$

For either of the original real two-history numerator and determinant kernels, let $K(x,y)$ use the separately vacuum-divided conditional rows, for example $s_2(x)\tau_1(y)-s_1(x)\tau_2(y)$ for the numerator. Taking the real part if needed commutes with the following averages. Equation (1) gives $K(Fx,y)=K(x,Fy)=-K(x,y)$, also after symmetrizing the two history orders. Assigning identity to every source-clover link makes $K$ vanish identically in the other history while the conditional vacuum is positive. More generally, either this conditional kernel vanishes identically or each nonzero value has both signs on paired fixed-data assignments.

Give the two histories their independent positive fixed-data probabilities $Z_m(x)dx/Z_N$ and $Z_m(y)dy/Z_N$, with $Z_N=\int Z_m(x)dx$. Condition each on its own two-element orbit and choose any representative of each. The exact conditional expectation of $K$ is

$$
 K(x,y)\tanh(\beta H(x))\tanh(\beta H(y)).
 \tag{2}
$$

Indeed the conditional probabilities in the first orbit are proportional to $1$ and $e^{-2\beta H(x)}$, and the second orbit is independent. Equation (2) is independent of the two representative choices. Its expectation under the two orbit marginals is exactly $P/Z_N^2$ for the numerator, or $\widehat\delta/Z_N^2$ for the determinant. It retains both independent physical integrations.

## Negative conditional weight in a strictly positive transfer correlator

There is a sharper sign-part bound on the same frozen slices. Change the six incident **spatial** bond signs independently, leaving both temporal signs equal to $+1$. At fixed exterior the resulting 64 normalized rows have uniform counting mean zero. In fact, at every sign assignment the Wilson ratio is measurable in the fixed links, so it cancels from the divided row. Each term in the surviving signed row has the product of two distinct incident signs at its source. A spatial-spatial leaf uses two freely varied signs, and a temporal-spatial leaf uses one. The sink and its raw complementary minor are invariant. Each such product has zero uniform mean, including after the unfrozen spatial integrals. This uses the six spatial changes on each fixed-temporal fiber. [Unconditioned eight-bond projection](../README.md#a-relative-second-moment-bound-for-the-full-ward-numerator) · [Earlier sign-part estimate before exterior integration](averaged_sign_parts.md)

Between any two assignments only the plaquettes crossing the corresponding cut of the eight incident directions can change sign. A cut with $k$ vertices on one side has at most $k(8-k)\le16$ crossing edges. Each changes the trace sum by at most two. Thus the maximum-to-minimum ratio of the positive weights $Z_m$ on the orbit is at most $e^{32\beta}$. For a real row $R$ put $R_+=\max(R,0)$ and $R_-=\max(-R,0)$. The two uniform sign-part sums agree, so with the actual orbit probabilities either weighted sign part is at most $e^{32\beta}$ times the other. This bound survives all orbit integrations. In particular let $R$ be the real conditional complete-current row whose mean is $c_2(t)$ under $d\mu(x)=Z_m(x)dx/Z_N$. Its strictly positive original transfer lower bound now gives

$$
 \int R_-\,d\mu
 \ \ge\ \frac{c_2(t)}{e^{32\beta}-1}
 \ =\ \frac{c_2(t)}{N^{128}-1}>0
 \qquad(\beta=4\log N).
 \tag{3}
$$

Indeed $\int R_+\,d\mu=c_2(t)+\int R_-\,d\mu$. Thus even the full strictly positive selfcorrelator has negative conditional rows on a set of positive physical marginal measure, with every unfrozen spatial link already integrated. [Full-current transfer bound](../physical_current_floor.md)

The same comparison bounds $|\mathbb E f|$ by $\tanh(16\beta)\mathbb E|f|$ on each six-sign orbit for every real $f$ with zero uniform counting mean there. At fixed independent orbit data the real $K$ has this zero uniform mean in either history separately. The averaged function of the first signs still has zero uniform mean after the second signs are integrated with their own probability. Two applications give
$$
 \left|\int K(x,y)\,d\mu(x)d\mu(y)\right|
 \ \le\ \tanh^2(16\beta)
     \int |K(x,y)|\,d\mu(x)d\mu(y).
 \tag{4}
$$
The absolute value on the right follows the unfrozen spatial integrals in each row. At $\beta=4\log N$ the factor is $[(N^{128}-1)/(N^{128}+1)]^2$. Its sign information permits either orientation of the remaining expectation in (2).

## October observations and physical scope

A normalized October attachment with both terminal integrations performed has input likelihood one. For an actual terminal gauge observation with nonnegative pullback $L$, pair the **full fine inputs** $U,FU$ before integrating the remaining links. Write $H$ for the same plaquette sum at $U$. With the raw Berezin coefficient included in the odd mark and the positive Wilson gauge weight used for the orbit average, the exact one-history multiplier at positive orbit likelihood is
$$
 \frac{L(U)-e^{-2\beta H}L(FU)}{L(U)+e^{-2\beta H}L(FU)} .
$$
Independent observations give the product of the two respective multipliers. The reduction to $\tanh(\beta H)$ requires equal likelihoods on that pair. An actual gauge transformation preserves the original gauge-invariant row pointwise. The spatial center change here changes fundamental plaquette traces. [Original October pullback](../README.md#october-push-and-scope) · [Observed fundamental plaquette paths](october_local_plaquette.md)

The lower cap endpoint $m=-1/2592$ is outside the negative-side forest interval once $\beta>31104/25$. Even inside that interval, (2) requires an oriented estimate of its remaining physical expectation. Neither (3) nor (4) supplies one. The [pinned PR 166 criteria](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2ba2f6970e4f4ab87f25911f5f1dcb94287b9151/n1/milestones/B08_refinement_1_5.md) require the complete lower and upper physical signs at every required cutoff on the same coupling family for B08.3.3 and B08.3.4, and admissible actual roots or regular residual witnesses with $N\mathfrak m\to0$ for the remaining B08.3.5 acceptance. A complete original residual construction may discharge the whole conjunction directly. These three obligations remain open.
