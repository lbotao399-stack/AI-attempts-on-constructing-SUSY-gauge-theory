# A cubic logarithmic moment at physical mass and the zero-mass tails

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **c74f7919453ea491c2e0432fc31a4f865dfb2f6d**.

Keep [physical pressure (1)](overlap_scale_pressure_dec22.md)
and [the two surpluses (2)](overlap_scale_sources_dec22.md)
at **82ca02f618cc2655224014ecd91abee022f959bb** with
$N=32\cdot3^i$, $A=N^3$, $V=N^4$, $\ell=1+\log\beta$,
$\kappa=1/100000$, $\beta/\log N$ in a compact positive interval.
Use the same adjoint Majorana vacuum, gauge product and thermal spin.
For a function $\Phi$ of the absolute singular logarithm use
[the free center of §2](overlap_sewing_endpoint_dec20.md),
$$
 h_\Phi(0)=12\int_{[-\pi,\pi]^4}
       \Phi(|\log q_0(k)|)\frac{d^4k}{(2\pi)^4},\qquad
 H_\Phi(F)=\frac1V
       \sum_{j\ {\rm complex\ slots}}\Phi(|\log\sigma_j(F)|).
$$
Here $q_0$ is the free massless singular value. The free integral
is finite in all cases below by its linear zero at the origin and
positivity elsewhere. Let
$$
       a=A\ell\beta^{-1-\kappa},\qquad
       T=C_*N(1+\log N)
$$
with $C_*$ sufficiently large in [two halves (1)](overlap_common_sources_dec22.md).

For every fixed $\epsilon>0$ the following hold eventually.

* At any positive mass $m\to0$ with $m\ge N^{-\delta}$ for fixed
  $\delta>0$, take $\Phi(x)=x^p$, $3\le p<3+\kappa$. Then
  $$
       \boxed{\displaystyle
        \mathbb P_m\{|H_\Phi(D_m)-h_\Phi(0)|>\epsilon\}
                                                     \le e^{-a}.}    \tag{1}
  $$
  This includes the ordinary cube at $m=1/N$ with **all** slots.
* At zero mass take $D'=D+Y_1Y_2^\dagger$ with $rT\le a$
  and the same norm bound $B_0$ as in the two surpluses.
  For $F=D,D'$ use any of the following readings $H$ and
  the indicated $\Phi$. Capping means replacing the argument of
  $\Phi$ by its minimum with the cap, also for zero singular values.
  Trimming means removing the stated number of **smallest singular
  values**, leaving the divisor $V$ unchanged.
  * For $\Phi(x)=x^2$ cap at $\exp(\beta^{1/2+\kappa/4})$.
  * For $\Phi(x)=x^2/(1+\log(1+x))^p$, $1-\kappa<p\le1$,
    cap at $2T$, or trim the first $\lceil N^2\ell^2\beta^{-2-\kappa}\rceil$
    slots without a cap.

  Then with $p'=|\det D'|^{1/2}$,
  $$
   \boxed{\displaystyle
    \frac1{Z_0}\int\sup_{Y_1,Y_2}
       [p'\mathbf1_{\{|H(F)-h_\Phi(0)|>\epsilon\}}]\,d\mu_\beta
                                                    \le e^{-a}.}     \tag{2}
  $$
  Use zero for the bracket at $p'=0$. For $F=D$ the same
  bound holds with the supremum of all mixed unit-row readings
  through degree $r$ in place of the updated weight. For both
  matrices it holds in the actual fixed-grid top probability,
  by the specialization after (2) in the two surpluses.
  No unrestricted square at zero mass is claimed.

## 1. Shortening the tested ends

For (1) use physical pressure (1) with the lower threshold
$C_1 d\ell$ for $d=\lceil\beta^{2/3}\rceil$ instead of
$\lceil\beta^{3/4}\rceil$. Here are the changes to its proof.

In [intervals §§1–2](overlap_scale_intervals_dec22.md) leave
$u_0,\theta,d_*,s,\tau=s^{1/4}$ fixed. The comparison through (3)
does not use $d$. At the new depth we have
$$
 \begin{aligned}
 d u_0^4&\le C\ell^2\beta^{-4/3}=o(\tau^3),&
 \theta\ell/(d s)&\le C\ell^{13/7-33}\beta^{-1/42}=o(1),\\
 \tau d&\ge \ell^{33/4}\beta^{7/24},&
 \ell^4/(\beta d\tau^4)&\le \ell^{-29}\beta^{-1/6}=o(1).
 \end{aligned}                                                       \tag{3}
$$
The first inequality pays for the discarded low bands in
[prescribed half §1](overlap_length_boundary_dec22.md). The
conjugated trace term divided by $h=c\tau d$ still costs
$C A d\tau^4/h=C' A\tau^3$. The second inequality now pays
for the cut increment in intervals (4), and $h/\ell\to\infty$
pays for all retained inverse errors. Conditions (5)–(6)
use only $k\ge24d$ and $k+1\le2N/\beta$.

For the separate end tests of [ends §2](overlap_doubling_ends_dec22.md)
the short regularization comparison in
[inverse coupling §1](overlap_length_sources_dec22.md) uses
$d u_0^4\le C\tau^3$, the reflected band estimate at every
length, and the free fourth power estimate at $\tau\ge1/N$,
$d\le N$. In [low momenta §§2–4](overlap_common_end_dec22.md)
the denominator $s'+|p|+1/d$ for regularization $s'=\tau,\eta$
is bounded below by $s'+|p|$ as before. The rows on a layer
have the same fourth moment, and the truncation at distance $d$
of an exponential with rate at least $c\beta^{-1/1000}$ still
costs less than every inverse power of $\beta$. Thus the same
two regularizations, squared errors and outer-link tests apply.
The inner strip of length $\lceil\beta^{0.05}\rceil$ lies inside
these ends. In [the tree §1](overlap_scale_tree_dec22.md)
the last bound of (3) is exactly the rank absorption at low
levels. The high-level proof splits at arbitrary depths and
is unchanged. This verifies the shortened ends through the
pressure estimate, including $q/N\le1/(24d)$ and the same
directed cut packing. It is here that the improved interval
increment is needed.

## 2. One family of tail tests

At $1\le s\le2T$ let $P(s)=\log(Z_{e^{-s}}/Z_0)$. Combining
[corner pressure (2)](overlap_corner_pressure_dec19.md),
§1 and the two-half estimate gives
$$
 \frac{P(s)}V\le C
 \begin{cases}
 e^{-2s}+\ell^{33}\beta^{-3/2},&s<C_1d\ell,\\
 \ell\beta^{-1-\kappa}
       [\beta/N+(\ell+\log(1+s))/s],&s\ge C_1d\ell,
 \end{cases}
 \qquad P(T)\le C a .                                                \tag{4}
$$

For (2) apply the two surpluses at all dyadic $s$ from one to
$T$ and also at $T$. For (1) apply the same argument to the
massive singular list, since
$$
 p_m\exp\!\left[\tfrac12
   \sum_{j\ {\rm complex\ slots}}(x_j(D_m)-s)_+\right]
                  \le p_{\max(m,e^{-s})},\qquad
          Z_{\max(m,e^{-s})}/Z_m\le e^{P(s)}.
$$
Here $x_j=\log^+(1/\sigma_j)$. By exponential Markov, with
exception at most $e^{-2a}$ in the respective units of (1),(2),
every tested surplus is bounded by $C_{B_0}(a+P(s))$.
Indeed $rT\le a$ and the logarithm of the number of tests
is $o(a)$. For (2) the union bound is on the integrated
supremum using the pointwise inequalities. On $D$ leave out
the first $r$ slots in this step and only in this step.
The other two lists have no removal.

For $4\le v\le2T$ the number of remaining $x_j\ge v$ is at
most $C(a+P(v/4))/v$ using the preceding test at or below
$v/2$ and monotonicity. There are at most $C a/T$ entries
above $2T$ by the test at $T$. For $D$ restore up to $r$ to
the latter count. Since
$$
   a/T\le C N^2\ell\beta^{-2-\kappa},
$$
the trimmed sum in (2) has removed all entries above $2T$.
On $D$ the first $r$ slots if capped contribute at most
$4rT^2/V\le4aT/V=O(\ell\beta^{-\kappa})=o(1)$.
Positive logs of singular values above one are bounded by
$\log(1+B_0^2)$ for $D'$.

## 3. Integrating the tails

Fix $u>4+\log(1+B_0^2)$ and write $S$ for the cap, also
using $S=2T$ for trimming. For (1) use $S=\delta\log N$
since $\sigma_j(D_m)\ge m$. Up to the negligible restored
contribution, the excess of the reading over its truncation
at $u$ is at most
$$
                   C\int_u^S\frac{\Phi'(v)}{v}
                                     \frac{a+P(v/4)}V\,dv .         \tag{5}
$$
This follows by summing the positive derivative on the
interval from $u$ to each capped value greater than $u$.

For (1) use $\Phi'(v)/v=p v^{p-2}$. The exponential part
of (4) in (5) costs $C_p\int_u^\infty v^{p-2}e^{-v/2}dv$.
The other terms are bounded by
$$
 C_{\delta,p}\left[
 \ell^{33}\beta^{-3/2}(d\ell)^{p-1}
       +\ell\beta^{-\kappa}\beta^{p-1}/N
       +\ell^2\beta^{p-3-\kappa}\right]=o(1).
$$
Indeed $(2/3)(p-1)<3/2$ and $p<3+\kappa$.
This is the reason for shortening the ends before taking
the cubic moment.

For (2) write $p=0$ for the ordinary square. In these cases
$\Phi'(v)/v\le2/(1+\log(1+v))^p$. Below $4C_1d\ell$ we pay
$C e^{-u/2}+o(1)$ as before. For the constant terms $a/V$
and $\ell\beta^{-\kappa}/N$, their sum times the integral
is at most
$$
        C\ell\beta^{-\kappa}\frac{S}{N(1+\log S)^p}.
$$
This tends to zero for the smaller cap, and for $2T$ it is
$O(\ell\beta^{1-p-\kappa})=o(1)$. For the last term in (4)
use $\ell\le C\log v$ on this part of the integral. Its cost is
$$
         C\ell\beta^{-1-\kappa}(1+\log S)^{2-p}.
$$
At the smaller cap this is $O(\ell\beta^{-\kappa/2})$.
At $2T$ this is $O(\ell\beta^{1-p-\kappa})$. Both vanish.

Finally the truncation at fixed $u$ has bounded variation
in the singular value, with its constant value assigned at zero.
For (2) the rank comparison costs $C_{u,B_0}r/V$ and trimming
costs at most $C_u\lceil N^2\ell^2\beta^{-2-\kappa}\rceil/V$.
For (1) use uniform continuity on $[0,1]$ and the change
of singular values by at most $m$. Apply the closed-word and
face bounds of [common exception §3](overlap_sewing_endpoint_dec20.md)
to the unperturbed truncation. Their exceptional cost in (2)
is at most $(1+B_0^2)^{r/2}\exp(CV-c_{\epsilon,u}\beta V)$.
For (1) use $p_m\le1$ and $Z_m\ge Z_0$ for the same bound
without the rank factor. Take $u$ large for the free tail and
the exponential integral in (5), then $N$ large. This proves
(1)–(2). The estimates allow the few excluded zero-mass slots
to affect the terminal Schur operator.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
