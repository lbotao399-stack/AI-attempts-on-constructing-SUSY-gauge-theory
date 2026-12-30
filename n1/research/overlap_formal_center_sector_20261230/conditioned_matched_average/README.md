# What paired observations determine about the first cut deficit

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· [907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· original adjoint overlap, D11/A09 · 30 December 2026 UTC
· Renko6626, human operator · OpenAI Codex · [verification](receipt.md)

**The matched-mean bound (T4) is open.** We prove a uniform
bound on the part of the posterior comparison requiring three
or more jointly read links at the first node. Its error tends
to zero in the requested absolute AC units. This holds for the
full trace without a tail assumption on its size, with the original
matched exterior distribution. We also control a part of the
variation over longer histories. Neither result bounds the
difference of the two remaining exterior averages.

This is an independent local supplier on main
`2132234d97c878a75827fbc268fe8642d228f42d`.
CF refers to the read-only conditioned_first_defect packet
`c58ea1dab5f8e20f96645ed08d7d4223796eb34f`.
The [receipt](receipt.md) gives the primary proofs and aliases.
All estimates use the same input hypotheses as CF unless
sharpened explicitly. Constants can depend on the physical
side, flux, fit, fixed restrictions and design exponents.

## What is measured

Use $V=N^4$ on equal even sides $N=32\cdot3^i$ and
$a^{-1}=32\cdot3^j$ with $aN$ fixed and sufficiently large.
Refine first along the given trajectory with
$\beta\asymp\log N$. Use the original fit where assumed.
For closed binary $B$ and flux periods $b_{ij}$ let
$$
 h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2,\quad
 r=h+2,\quad \rho^2=(1+\log\beta)/\lfloor\beta^{1/12}\rfloor,
 \qquad t=(a\rho^2)^{r/2}.
$$
Work separately in each of 36 even and 28 odd flux labels.
Fix a sign $\chi$. Let $\mathcal I=\{|\nu|=2h\}$,
$\mathcal A=\{\nu=2\chi r\}$, with the fixed removals on
$\mathcal A$ of PI/odds and CE/README when testing the residual.
These can include the eligible connected masks through
$10\log N/\log\log N$ edges and translated Dirichlet boxes
of $o(\beta)$ edges under PI's stated hypotheses, at its
$\theta=0$ and fitted slope, in both minimal signs. No removals
from $\mathcal I$. Use exactly the same sets for the entire sweep.
The estimates also specify which results allow no removals or
other fixed measurable restrictions.

The actual one-Majorana density at the top height on $T$ is
$$
 P_T=\frac{\mathbf1_T w\,d\mu_B}{\int_T w\,d\mu_B},\qquad
 w=t^{-k}\prod_{j=1}^{6V}\max(t,\sigma_j)
   =\prod_{i=1}^{3V}\max(t^2,a_i),\qquad
 k=h,r\quad(T=\mathcal I,\mathcal A).
$$
Use increasing singular values $\sigma_j$ once per skew pair.
The $a_i$ are squared heights on the opposite Weyl space once
per quaternion line, choosing either fixed chirality at index
zero. If $2s$ complex zero modes occur there are $(s-k)/2$
zero heights on this space. They are all retained. The identity
is CE/defects (C1). Work after positivity of the two endpoint
integrals. In particular there is no division by a vanishing
fieldwise vacuum.

For $0\le x=1-y^2/t^2\le1$ use
$$
 d_i(x)=\min(x,(1-a_i/t^2)_+),\quad U_l=\sum_i d_i^l,\qquad
 g_{T,j}=[z^j]\log E_T\prod_i(1-z d_i).
$$
This is one fixed law per event. Put
$\|f\|=|f(0)|+\int_0^1|f'(x)|\,dx$ on absolutely continuous
functions. By CE (C6),
$$
 \Delta_1=g_{\mathcal A,1}-g_{\mathcal I,1}
   =E_{\mathcal I}U_1-E_{\mathcal A}U_1,\qquad
 2g_{T,2}=\operatorname{Var}_T U_1-E_T U_2 .
$$
The first requested estimate is $\|\Delta_1\|=O(1)$.

## The actual matched target

Use $X\sim P_\mathcal I,Y\sim P_\mathcal A$ independently
**before** observations. Write $G$ for normalized pure corrected
gauge measure in this flux. We use CF/probes (H1),
$$
 \int (dP_T/dG)^2\,dG\le e^{C V s_*},\qquad
             s_*=(1+\log\beta)^{33}\beta^{-3/2},
$$
including its lower tube assumptions. For [coarse](coarse.md)
(E4)–(E8) also use the stronger CE/defects (C4) pressure
input. No order-one matching is assumed in either bound.

Use one positive direction and fixed transverse parities,
$d=V/8$ parallel links. At each take the conditional pure
gauge CDF of a specified incident **corrected** plaquette
trace given the links off this class. No face contains two
class links. Hence the continuous ranks are conditionally
independent uniform under $G$. Keep the same $q$ dyadic
equal-probability bins and rank functions at every length.
Independence after applying the index and spectral weights
is never assumed.

In the design formulas only, $a$ denotes a growth exponent.
Use $a>0,b\ge0,a+b<1/2$ and
$2\le q\le C\beta^b$ a power of two. For fixed $D_0>0$ use
$$
 m_*=\lceil\beta^a\rceil,\quad
 n=2\left\lceil\frac{8(D_0+40)}{1/2-a-b}
             \frac{\log N}{\log\beta}\right\rceil,\qquad
 m_j=m_*(1+j^2),\ 0\le j\le n .
$$
For a uniform ordered $m$-subset $S$ independent of the fields,
read the individual bins $H_S$. Define the matched measure
and expectation by
$$
 d\Omega_m=q^m\mathbf1_{H_S(X)=H_S(Y)}\,dS\,dP_\mathcal I\,dP_\mathcal A,
 \quad P(m)=\Omega_m[1],\quad E_m=\Omega_m/P(m).
$$

CF/matching (T4) asks, with $U=U_1$, for
$$
 \|F_{m_j}\|_{\rm AC}
   :=\|E_{m_j}(U(X)-U(Y))\|_{\rm AC}\le C(1+j)^\theta,\quad
                            0\le\theta<1.
$$
Use of this estimate for the first coefficient via CF (T2)
is a sufficient route. The score may be replaced in the
integrated first comparison by the remaining $Y_1$ of CF (M3),
chosen independently of the design. The final paragraph of
[exchange](exchange.md) gives the matched-law error accounting.

## New estimates

1. **Interior of the sampled mask.** Fix the full exterior of
   one field. Average the other field before predicting the
   first field's posterior mean. [Prediction](prediction.md)
   and [pair](pair.md) give, for either side and $l=m_*$,
   $$
     E_m\|E_m[U\mid S,Z]-(QU+v_k)\|_{\rm AC}
      \le C l\log N\,(C'\sqrt{l s_*})^{k+1}.
   $$
   Here $Z$ includes every link outside the last $l$,
   $Q$ is the native posterior on those links, and $v_k$ is an
   explicit bounded correction using probability and score
   tables on at most $k$ of them. The opposite tables use the
   prefix conditional law. At $j=0$ this covers **all** sampled
   links. At $k=2$ the error is
   $O(\beta^{5a/2-5/4}(1+\log\beta)^{99/2})=o(1)$.
   At $k=1$ it is $o(1)$ for $a<1/4$. For example at
   $a=1/4,b=1/8$ use pairs, giving power $-5/8$ before logs.
   At every node one can take the entire mask by increasing
   the support cutoff to $o(m)$ with $N^{o(1)}$ entries and
   error $O(\beta^{-\epsilon})$ for any fixed $\epsilon>0$.
   These are entry counts with function-valued scores, without
   a cost bound for computing the interacting tables.

2. **Erasure and integration.** [Exchange](exchange.md) (S2)
   bounds the error of keeping a common message of
   $O(\log\beta)$ bits at any node. It uses the full histograms.
   (S3)–(S5) isolate the effect of erasing the suffix observation
   entirely on the part of the spectral change below
   $\beta^c$, $c<3/4-a/2$. The remaining change costs at most
   $C l\log N$ times its actual probability in the posterior
   resampling experiment. No estimate of that tail is assumed.
   A higher-degree construction at the end of prediction.md
   controls even positive approximations to the individual
   marginal weights in total variation. At the first node
   it uses all labels.
3. **Geometry of the spectral score.** [Coarse](coarse.md)
   constructs an exterior space of rank
   $\le N_X(5t)+C m\log^2 N$ capturing all completions at once.
   It preserves the hard determinant via Schur compression
   before clipping. In the first comparison one can exclude
   spatial neighborhoods of radius $\lfloor\beta^{5/8}\rfloor$
   of the sampled links at cost
   $O(\beta^{-1/100000}(1+j)^{1/2+a+b})$. This estimate
   concerns the spatial part of the full trace, retaining
   the forced index correction. It allows no corresponding
   removal from the determinant.
4. **Change across nodes.** [Probes](probes.md) proves positive
   normalization, match-count concentration, a summable variance
   budget and sublinear growth of a portion of the change
   $F_{m_j}-F_{m_*}$. It includes the second reading of CF.
   Only correlations with the **total** number of matching
   labels survive in this change. (P7) bounds the part with
   conditional score slope at most $\beta^c$ in normalized
   count for $c<9/4-a/2-3b/2$. The residual is signed and
   explicit.

5. **Limits on exterior comparison.** [Local](local.md)
   bounds the conditional collision error when a vanishing
   fraction of links is reserved for further sampling.
   Revealing all unsampled links can instead give nearly
   singular exterior weights on common modular count
   selections of matched mass at least $N^{-o(1)}$.
   With a fixed large modulus the first-node selection even
   has positive order-one mass and the support of the
   conditional overlap can be made small. With no selection
   the same obstruction works after observing an additional
   count residue involving the sampled links too.
   This gives no lower bound on the spectral mean.
   The prediction estimates require neither joint posterior
   closeness given both exteriors nor a uniform local predictor.

## First open comparison

A concrete next test is to use $k=2$ at $m_*$ and integrate
the two terms $QU$ and $v_2$ of (S6) under their *own matched
exterior measures*. Their joint signed difference must be
bounded for the first node. It could cancel even if the
separate contributions grow. The first term involves the
spectral response outside the observed links and the exact
interior average. The second can be tested using the singleton
and pair probability tables and their score covariances.
The estimate for the part beyond these tables is absolute.
For all the other nodes one possible further input is the
large-slope term of (P7) bounded by $C(1+j)^\theta$ with
$\theta<1$. Both tests are open. No implication from
an $o(M)$ pressure error to such a bound is used.


## Original normalization and scope

Integrate periodic fundamental $SU(2)$ links with probability
Haar at zero angle, using all components and
$$
 d\mu_B=\prod_p W_\beta((-1)^{B_p}U_p)\,dU,\qquad
 W_\beta(X)=e^{\beta\operatorname{Tr}X/2}
                \int f(Y)f(X^{-1}Y)\,dY ,
$$
where $f(Y)=e^{-1/(1-v)}$ for
$v=240^2(2-\operatorname{Tr}Y)<1$, zero otherwise,
with ordinary fundamental trace. Use all four AP seams in the
adjoint shifts before the mass-one Wilson sign. The operator,
index and oriented polynomial are
$$
 D=(1+\Gamma\operatorname{sign}H_W)/2,\quad
 \nu=\operatorname{Tr}\Gamma(1-D),\quad
 C=J_{\rm spin}^{-1}\Gamma,\quad p(m)=\operatorname{Pf}(C[D+m(1-D)]) .
$$
Keep the positive Berezin exponent, site-spin-color order,
$\operatorname{Pf}C=1$ and $s\equiv\nu/2\equiv h\bmod2$.
Then $c_h=[m^h]p=\prod_{j>h}\sigma_j$, $z_h=\int c_h\,d\mu_B$
and $p(0)=0$ identically for odd parity. Keep the undivided
saturation polynomials, left odd sources and original equation
subtraction of F/sources. No sea mass is introduced. A central
link lift with compensating coboundary preserves the corrected
plaquettes and adjoint shifts, pulling back all spectators.
Moving a spin cut conjugates by site signs acting also on rows.
Holonomy and flux remain distinct. No relative vacuum equality
or new target selection is used.

The necessary first-coefficient test for the particular
sufficient connected series CE/defects (C9) differs from
the integrated excess-count comparison. The latter can
benefit from cancellations beyond (T4). Neither the full
series, the single-sector (C7) input, the clipped index
odds of PI/odds (O1), the protected weight nor the physical
row estimate low_list/words (R8) follows here. No change
of mass or fitted target, cutoff limit or volume result
is claimed.

For the finite replay in this directory run
`python3 -I -B -W error replay.py` with Lean 4.19.0 or 4.32.0
and SymPy 1.14.0. [Receipt](receipt.md) includes the exact
source checks and scope review.
