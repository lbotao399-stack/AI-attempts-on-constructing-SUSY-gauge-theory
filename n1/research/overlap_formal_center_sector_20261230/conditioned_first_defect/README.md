# Matching the first conditional cut deficit

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· [907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· original adjoint overlap, D11/A09 · 30 December 2026 UTC
· Renko6626, human operator · OpenAI Codex · [verification](receipt.md)

**The uniform $O(1)$ matching remains open.** We bound the part
of the first coefficient assigned to links where the actual low
operator responds in sufficiently many independent directions.
We give a comparison of the remaining deficit on matched gauge
observations with a bounded total weight. A family of actual
magnetic backgrounds shows how a large difference can evade
local matching on rare events, even in this remaining part.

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

## What the estimates give

1. **One or two actual links.** [Response](response.md) (R2)
   gives a weighted probability at most
   $(1+\log N)^{O(1)}(t/u)^{p+2l}$ for a $p$-dimensional
   compressed derivative of size $u$ with $l$ independent
   quaternion singular directions in a single variation,
   $l=1,2$. The factor $2l$ comes from a centered minor with
   the true hard product, even with arbitrarily many other low
   modes. The geometric weight (R3) measures the room to vary
   within the actual event. Its lower bound on interior
   neighborhoods does not extend automatically across a
   protected removal boundary.
2. **Spatial contribution.** [Moments](moments.md) (M1)–(M6)
   uses $u=N^{-1/20}$, $p=3$ for $h=0$ and $p=1$ for $h=1$.
   For response and geometry as specified there, the contribution
   in AC norm from polylogarithmic neighborhoods of all such
   links is at most $N^{-3/4+o(1)}$ or $N^{-7/20+o(1)}$
   respectively. This includes spectral allocations to lines
   concentrating there. With the two-link test the retained
   part's own variance vanishes. Its mixed covariance reduces to
   one with a uniformly small sum of conditional profiles.
   Coverage of the entire deficit and a sufficient fluctuation
   estimate are both missing.
3. **Matched rank readings.** [Matching](matching.md) (T2)–(T6)
   recovers both coefficient differences in AC to any polynomial
   accuracy from signed combinations of ordinary matched readings.
   It uses a common family of gauge probes with growing numbers
   of links and bounded total absolute mass. It cancels the
   explicit low-order covariance correction of [raw](raw.md)
   (U3). The design-averaged measure itself is controlled in
   $L^2$ in (T6). For the first coefficient one can use just
   the remaining score of (M3). A concrete missing estimate
   is (T4) on these paired histories, allowing the bound to
   grow as $(1+j)^\theta$ with node number $j$, $\theta<1$.
   [Probes](probes.md) also controls the effect of many
   simultaneous scrambled readings even given an exterior,
   averaged under the actual laws.
4. **Width three.** [Coarse](coarse.md) (W1)–(W7) transfers
   both coefficients to the actual first block with vanishing
   error and hard factor included. On fine link bins it bounds
   the variation within each bin and the cost in total variation
   of the conditional tilt. The comparison between bin weights
   on the two events is still needed.
5. **Failure of local prediction.** [Local](local.md) (L1)–(L4)
   covers zero flux and six single-period fluxes. Gapped and
   resonant holonomies separate the first deficit by order
   $N^2/\sqrt\beta$ even after the responsive part is removed.
   Suitable conditioning events in the original laws give
   identical joint observations off a small box whenever the
   observations miss one of the specified cuts. Other selections
   exactly match the first endpoint mean while the second
   coefficient differs by order $N^4/\beta$. Their log
   probabilities are $-9V\log N+O(V\log\beta)$.
   This defeats uniform prediction on those selections.
   The effect of the example on the original means is negligible.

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

Bounded $\|\Delta_1\|$ is necessary for the particular sufficient
test CE (C9). It need not be necessary for the integrated
comparison. Even the first two terms would leave higher connected
orders and the single-sector hypothesis CE (C7). PI/odds (O1)
also involves the clipped index odds. No bound for the entire
integrated $D(t)$, the protected ratio, or the separate full
physical-row condition low_list/words (R8) follows. No continuum
or volume conclusion is made.

See [receipt](receipt.md) for aliases, inputs, dependencies,
the exact commands and review scope. For standalone finite replay
run `python3 -I -B -W error replay.py` here with Lean 4.19.0 or
4.32.0 and SymPy 1.14.0.
