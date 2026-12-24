# The drift of the twice varied gauge field on a physical current patch

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2 and D01.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [local moments (1)–(5)](overlap_current_flow_moments_dec24.md)
through **1fda9aa4ac75ad50084a00e45559f25965f1c78c**.
Keep $q=C_0\ell^{32}/\sqrt\beta$, $\ell=1+\log\beta$,
$R\le2\beta^{2/3}$, the same exterior weight, mask and
failure probability $b$. In bounds below $C\ell^C$ can
change from line to line. Write
$$
             \epsilon_p=(e^{-c\ell^5}+e^{C\ell^2} b)^{1/(2p)} .
$$
A polynomial times this error can be absorbed by changing
$c,C$ for $p\le\lceil\ell\rceil$.

## 1. A derivative from counting two-norm to one output

Use [force (4)–(5)](overlap_folded_force_dec24.md),
blob **4b527f4d8ae0d5492db485a7fbdf754a340a2ed4**,
with just $B_{\rm c}$. The metric, logarithmic reference
equation and relative equation are
[heat (1)–(7)](overlap_folded_heat_dec24.md),
blob **d44e777a02b5c945bc00df1054364a658cc419b3**.
For $r=\sqrt{1+t}\le C R$ and every initial smoothing
length $1\le l\le r$ as in heat (1),
$$
             \boxed{\|\widehat M_t'\|_{2\to\infty}
                         \le C\ell^C r^{-2}.}                      \tag{1}
$$
Use the frame of that proof. Here the derivative uses
the **reference** dependence on the initial logarithms,
or on the translated increments, with the gauge equation
recomputed in this fixed chart.

Write $P_u$ for the contracted local quadratic source in
[contracted variation (1),(5),(10)](overlap_folded_trace_dec24.md),
blob **98af398f9d801a6dbcdd35f1f4abafe009eef065**.
For the input variation $\delta X$ let $Y_u$ vary the
reference logarithms. With $\lambda=\sqrt{1+u}$ we have
$$
 \begin{aligned}
  \delta\widehat M_t&=K_t\delta B_{\rm c}
      +\int_0^t K_{t,u}
          [\delta P_u+(\delta\mathcal A_u)\widehat M_u]\,du,\\
  \|P'_u\|_{1\to1}&\le C\ell^C\lambda^{-3},\qquad
  \|P'_u\|_{\infty\to\infty}\le C\ell^C\lambda^{-4}.
 \end{aligned}
$$
The first line is variation of constants in the relative
equation, with initial value $B_{\rm c}$. The first bound
in the second line follows from the proof following
contracted (10) on the length-$\lambda$ domain at smoothing
one. For the second bound, (5) there controls $P_u$ by
$C\lambda^{-5}$ on a complex maximum-norm ball of additional
initial logs of radius $c/(\lambda\ell^2)$, with a fixed
decrease of $c$. Indeed the background segment parameter
satisfies $q\sqrt\lambda\,\ell^2=o(1)$.
Cauchy's formula gives the bound. Thus
$\|P'_u\|_{2\to2}\le C\ell^C\lambda^{-7/2}$ by the two Schur
sums. For $u\le t/2$ propagate this with the heat (6)
row two-norm $C r^{-2}$ and integrate. For $u>t/2$
use the maximum-norm bound, bounded propagator row sum
and $\|\delta X\|_\infty\le\|\delta X\|_2$. Both contributions
are at most $C\ell^C r^{-2}\|\delta X\|_2$.

For the other source normalize $\|\delta X\|_2=1$.
Heat (6) gives $\|\partial^jY_u\|_2\le C\lambda^{-j}$
and $\|\partial^jY_u\|_\infty\le C\lambda^{-2-j}$
for $j=0,1$. By heat (5) and force (5), the two-norm of
$(\delta\mathcal A_u)\widehat M_u$ is at most
$$
             C\ell^C\lambda^{-1}(q\lambda^{-5/2}+q^2).
$$
The maximum norm gains $\lambda^{-2}$. Here
$q/\sqrt\lambda\le C/\lambda$. On the early part integrate
the first bound with $C r^{-2}$ using $q+q^2r\le C$.
On the late part integrate the second bound with the
absolute row sum, using the same inequality. The initial
term has the claimed bound by heat (6) and the bounded
finite-range derivative of the collar polynomial. Chart
differentials are uniformly bounded in all these spaces.
This proves (1).

## 2. Integrating a second, shorter flow

On the original pure law we claim, for any bond $e$ at
distance at most $D_0/4$ from the inner cube,
$$
       \|\widehat M_t(e)\|_{p,\chi}
        \le C\ell^C\left(q r^{-5/2}+q^2 r^{-1/4}
                              +q r^{-7/4}\right)+\epsilon_p .       \tag{2}
$$
We will retain also the deterministic bound
$C\ell^C(q r^{-5/2}+q^2)$ on the mask.

To check invariance, change the initial frames and remove
the two reference site velocities by their site rotations.
The two reference flows are then related at every time by
a site transformation. The relative variable is conjugated
at the initial endpoint of each bond by this time-dependent
transformation. The relative site velocity $d_{\bar U}^*Y$
transforms covariantly. The initial unit covariance is
unchanged, and the collar gradient transforms at the initial
bond endpoint. Hence $\widehat M_t(e)$ is conjugated at the
final time at the start of $e$. Its squared norm is gauge
invariant, also if two different choices of reference
velocity are used. This is the same covariance as in
contracted §2. For its derivatives one may recompute the
whole reference equation in the chosen frame.

Locality (2) of the moment calculation holds also after a
further heat input of length at most $r$. Indeed, for
reference variations of any fixed order use variation of
constants with heat (6) and the finite-range derivatives of
the reference equation. For derivatives of the relative
propagator, insert derivatives of $\mathcal A$ between
propagators. In the formula for $P_u$ there are two such
propagators with common input, and the local quadratic
tensor. Every resulting product therefore connects all its
derivative bonds to $e$ along heat kernels of lengths at
most $Cr$ or fixed shifts. The time integrals and all index
sums on the auxiliary torus cost at most polynomial factors.
This proves the claimed exponential bound as in
[locality §1](overlap_folded_locality_dec24.md).
Conjugating fixed derivative axes at the initial field
preserves the estimate for the invariant scalar.

Apply moments (3) to the vector $\widehat M_t(e)$, holding
$t$ fixed. Use outer heat time $s$ through $r^{1/2}-1$ and
write $l=\sqrt{1+s}\le r^{1/4}$. Fixed bounded $r$ can use
the deterministic bound. At the outer endpoint the initial
smoothing for the inner estimate is $r^{1/4}$. Thus force
(5) gives the first two terms of (2). At every intermediate
time the root of the contracted first square costs
$C\ell^C r^{-2}$ by (1) and $\|K_s\|_{2\to2}\le C$.
Its integrated price in moments (3) is $C\ell^C q r^{-7/4}$.

We give the contracted second derivative estimate explicitly.
Use the inner domain at length $r$ with segment parameter
$q_*=c_*/(\sqrt r\,\ell^P)$ for fixed $P\ge4$ and small $c_*$.
A fixed number of constant enlargements are allowed.
The inner vector at smoothing $l$ is bounded there by
$$
       C\ell^C(q_* r^{-5/2}+q_*^2/l)\le C\ell^C/(r l).
$$
The norm of the outer direction $K_s Z$ in the same domain
at smoothing $l$, with bounds divided by $q_*$, has
second mean square at most $C\ell^C r/l^3$ by heat (7).
The translated chart respects these bounds by
[iteration (3)](overlap_folded_iteration_dec24.md).
Two Cauchy estimates give $C\ell^C l^{-4}$ for the
contracted second derivative of the vector, uniformly on
this complex domain of the initial field before the outer
flow. At identity the contraction is zero. Indeed constant
color rotation acts by the adjoint on the vector and
orthogonally on the Gaussian inputs. The contraction is
holomorphic by linearity of the finite covariance contraction,
so Cauchy along the initial logarithms improves the bound to
$$
                      C\ell^C q\sqrt r\,l^{-4}.                    \tag{3}
$$
For the term linear in the outer drift one may use a
maximum-norm argument. A ball of additional logs of radius
$c/(r^{9/8}\ell^{P+2})$ respects the inner domain at
smoothing $l\le r^{1/4}$. Indeed the strongest difference
test has allowance $q_*l^{-5/2}\ge c_*r^{-9/8}\ell^{-P}$,
and the segment test allows $q_*/\sqrt r$ per bond.
Thus the first derivative in maximum norm costs
$C\ell^C r^{1/8}/l$.
Force (5) at the outer time bounds its drift including
the true collar error by $C\ell^C(q l^{-5/2}+q^2)$.
The integrated contribution of this term and (3) is bounded by
$$
 C\ell^C\beta^{-1}(q\sqrt r+r^{1/8}(q+q^2 r^{1/4}))
            \le C'\ell^{C'}q^2 r^{-1/4}.
$$
Use $r^{3/4}\le C\sqrt\beta$. This proves (2) without
requiring any sign on the trace of a vector derivative.

## 3. A difference of the drift

In the same logarithmic frame define
$$
                  D(r)=\min(q^2,q^2 r^{-1/4}+q r^{-7/4}).
$$
For a bond $e$ at distance at most $D_0/8$ from the inner
cube, $j=0,1$, we obtain
$$
 \boxed{\displaystyle
 \|\partial^j\widehat M_t(e)\|_{p,\chi}
 \le C\ell^C r^{-j}(q r^{-5/2}+D(r))+\epsilon_p.}                  \tag{4}
$$
For $j=1$ it suffices to consider $r\ge2$.
From time $t/2$ propagate the value there with $K_{t,t/2}$
and add the integral of $K_{t,u}P_u$ over the later half.
For the first term use the differentiated kernel (6) of
heat in absolute row sum and (2) at each bond. Minkowski
works also with the common subprobability $\chi\,d\mathbb P_W$.
For bonds beyond the region in (2) use the exponential
kernel tail and the deterministic bound. The second term
costs at most $C\ell^C q r^{-5/2-j}$. In fact $P_u$ is
bounded by $C\lambda^{-5}$ on its length-$\lambda$ domain
and vanishes at identity. Cauchy gives
$C\ell^C q\lambda^{-9/2}$ as in (3).
Integrate this with $(1+t-u)^{-j/2}$ for $\lambda$
comparable to $r$. Take also the deterministic estimate
of force (5). The additional term $K_t(B_{\rm true}-B_{\rm c})$
costs $C r^{-j}q^{12}$ and can be included throughout (4).

In particular for $2\le h\le\sqrt\beta$ and $h\le R\le h^{4/3}$
the long-time integral obeys
$$
 \int_h^R D(r)\,dr\le
       C\left(q^2 R^{3/4}+q h^{-3/4}\right)
                  \le C'\ell^{C'}\sqrt\beta\,h^{-2}.              \tag{5}
$$
The first term uses $R^{3/4}\le h$ and $h^3\le\beta^{3/2}$.
The second uses $h^{5/4}\le\beta$. This is the term where
the deterministic bound $q^2R$ alone loses a power at
the upper end of the length range.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
