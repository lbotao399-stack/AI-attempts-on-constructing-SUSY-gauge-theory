# Local singular measures and inverse moments without a ceiling on the volume

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14.2, C18, D01.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the physical law](wilson_zero_volume_target_dec24.md)
and [cubes (1)–(5)](wilson_zero_volume_cubes_dec24.md)
through **2e4ca7e495c5c25e6ab77663f77b400cc3f63f08**.
Fix $0\le m\le1/2592$, including $m=0$.
In this note the probability may be either $\mathbb P_m$ or
$\mathbb P_{\rm g}$. The singular matrix is always the actual
$|D|=(D^\dagger D)^{1/2}$. All sites have twelve complex slots.

## 1. Two length ranges

Let $\Pi_t=\mathbf1_{[0,t]}(|D|)$ and let $P$ project onto
the spin-color space of a nonempty deterministic set of $M$
sites. There exist constants $b_0,b_1,c>0$ independent of
both periods and the mass such that, with $t_*=b_0/N^2$,
$$
 \boxed{\displaystyle
  \mathbb E\operatorname{Tr}(P\Pi_t P)
   \le 12 M
    \begin{cases}
       e^{-c/t^2}, & t_*\le t\le b_1/\beta,\\
       e^{-c V}(t/t_*)^{c V},&0<t<t_* .
    \end{cases}}                                                    \tag{1}
$$
In particular $D$ is invertible almost surely also for the
pure measure at zero bare mass. No assertion of uniform
invertibility on the support of either measure is made.

Choose the small threshold $b$ in cubes (2) with a fixed
large exponent $A$ in cubes (3), and write $C_b$ for the
constant in cubes (4), enlarged to at least one.
Use $b_0=b_1=1/(4C_b)$, so $\beta\le N^2$ suffices.
In the first range use the largest grid side $L\le\sqrt{b_0/t}$.
Then $L>\sqrt{b_0/t}/3$ and $L\ge4$ for large $\beta$.
On vectors zero in every failing cube, sum (4) over
the passing ones to get
$$
    \langle u,Ku\rangle\ge 2t\|u\|^2 .
$$
On the range of $\Pi_t$, (1) of the target gives
$\langle u,Ku\rangle\le\|u\|\|Du\|\le t\|u\|^2$.
Thus $\operatorname{rank}\Pi_t$ is at most twelve times
the number of sites in failing cubes. On taking expectation
(3) of cubes gives at most $12V e^{-A L^4}$. Translation
invariance, with the diagonal sign restoring the translated
thermal seam, multiplies this by $M/V$ for the trace in (1).
No concentration assumption on individual singular vectors
is needed. In particular this use of a site projection does
not require $P$ to be a full cube.

For $t<t_*$ take the single cube of side $N$ and replace
$b$ in the good test by $b\sqrt{t/t_*}$. In the proof of
cubes (4) only the term paying for base values increases,
by $t_*/t$. The same increase on the entire right side
therefore suffices. Passage implies the lower bound $2t$
as before. In the failure bound for the $n=V/4^4$ small
cubes one now has
$$
       2^n(C b^2 t/t_*)^{n/2}
           \le e^{-A V}(t/t_*)^{V/(2\cdot4^4)} .
$$
This proves the second line with a common smaller $c$.
The exponent in this line is a sufficient one. The exact
finite-volume threshold has different constants and power.

## 2. The localized inverse

For any fixed $q>0$, $1\le p'<\infty$, $q p'\le c V/2$,
$$
 \boxed{\displaystyle
   \left(\mathbb E\|P |D|^{-q}P\|^{p'}\right)^{1/p'}
      \le C_q\left(\beta+\sqrt{\log(12 M)}+\sqrt{p'}\right)^q .}     \tag{2}
$$
The norm inside the expectation is the operator norm on
all supported columns, including choices made after seeing
the links. For the full-period passing event $G$ with the
**fixed** $b$, (2) with its left side restricted by
$\mathbf1_G$ holds for every $p'\ge1$.

Indeed $\|P\Pi_t P\|\le\min(1,\operatorname{Tr}P\Pi_t P)$.
For nonnegative moments at power at least one this gives
$$
       \big\|\|P\Pi_tP\|\big\|_{L^{p'}}
       \le\min(1,(\mathbb E\operatorname{Tr}P\Pi_t P)^{1/p'}).
$$
Over the range $[t_*,b_1/\beta]$ put
$T=\max(\beta/b_1,\sqrt{2\log(12M)/c})$.
The part of $|D|^{-q}$ above $1/T$ costs at most $T^q$.
For the lower part use
$x^{-q}=q\int_x^\infty t^{-q-1}\,dt$, the operator order
and the triangle inequality in $L^{p'}$. The integral
over $[1/T,\infty)$ in the full representation already
costs at most $T^q$. On $[t_*,1/T]$ use (1) to bound
the contribution by
$$
     q\int_0^\infty t^{-q-1}
             e^{-c/(2p't^2)}\,dt\le C_q(p')^{q/2}.
$$
Here $T\le1/t_*$ for large $\beta$ since $M\le V$ and
$\beta=4\log(1/a)\le4\log N$.
On $(0,t_*)$, $\log(12M)\le cV/2$ eventually. By (1)
the contribution there is at most
$$
      \frac{q}{cV/p'-q}\, t_*^{-q}e^{-cV/(2p')}
           \le C_q (p')^{q/2}
$$
using $t_*^{-q}=b_0^{-q}V^{q/2}$.
On $G$ this last integral is zero since the lower
kinetic bound is $2t_*$. This proves (2).

For any field-dependent unit vector $v$ in the support,
(1) bounds $\mathbb E\|\Pi_t v\|^2$ by its displayed
right side. For $M\le C_1 a^{-4}$ and $t=b_1/\beta$
this is at most $e^{-c'\beta^2}$ eventually.
In contrast a rank estimate times the ambient volume
would leave no bound at fixed spacing as $N$ grows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
