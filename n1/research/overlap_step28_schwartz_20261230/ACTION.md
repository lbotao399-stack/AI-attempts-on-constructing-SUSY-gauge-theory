# Restricting the signed integral by the Wilson action

[Guide](README.md) · [Bulk pressure](BULK.md) · [Absolute minors](MINORS.md) · [Six-entry tests](ONEFIELD.md) · [Verification](VERIFY.md)

Let $V=N^4$ and $S=\sum_p(1-\operatorname{Re}\operatorname{tr} U_p/2)$
over all $96V$ fine plaquettes. Take $\beta\ge2\beta_0$ with
$K,\beta_0$ from [`Bulk.pressure`](ChargeLimit/Bulk/Bounds.lean). Put

\[
 Q=(2K+72\log 2)V+6\log\beta,\qquad
 A_q=\{U:\ \beta S/2\ge Q+q\}.
\]

The following is an estimate for the full interacting gauge integral
with the **massless** vacuum denominator. For every real $q$,

\[
 \frac1{Z_0}\int e^{\beta S/2-Q}w_\beta\,dU\le1,\qquad
 \frac1{Z_0}\int_{A_q} w_\beta\,dU\le e^{-q}.
\]

Indeed, the tilted Wilson weight equals $e^{48\beta V}w_{\beta/2}$.
Compare the two bounds at different couplings in
[`half_log`](ChargeLimit/Bulk/Tilt.lean), then use
[`moment`](ChargeLimit/Bulk/Moment.lean) and [`tail`](ChargeLimit/Bulk/Tail.lean).
This already pays for the exponentially large ratio $Z_W/Z_0$
on the discarded event.

## What becomes small

The oriented physical vacuum density lies between zero and $w_\beta$.
Use the tangent inequality $1+x\le e^x$ with $x=\beta S/2-Q$ to get
[`energy`](ChargeLimit/Bulk/Mean.lean),

\[
  \langle S\rangle_0/V\le 2Q/(\beta V).
\]

Thus the [mean action density goes to zero](ChargeLimit/Bulk/SmallAction.lean)
on every article scaling path. With $q=V$, every retained field
has $S/V\le 2(Q+V)/(\beta V)$, uniformly vanishing as $\beta\to\infty$.
The bound concerns a spatial average. A small fraction of large
plaquettes is compatible with it. A sup-norm chart hypothesis on all
links would require additional work.

## Ordered insertions and normalization

For the mixed letters of the article, with an arbitrary matrix $Z$,
let $b(m)$ be the [single-letter costs](MINORS.md) and
$B_\ell(Z)=\prod_i\sum_m |Z_{\ell_i m}|b(m)$. At every list of sites
including coincidences, the part of the signed expectation over $A_q$
has modulus at most $e^{-q} B_\ell(Z)$. This follows from
[`source_tail` and `words`](ChargeLimit/Bulk/Insertions.lean).
The estimate divides only after integration. All zero modes are allowed.

Let $T$ denote the original joint test functional and $T_{<}$ the same
numerator restricted to $A_q^c$ and still divided by the original vacuum.
For arity $k$, $d=4k+1$, spacing $0<a\le1$, and
$M\ge\sup_x (1+\|x\|)^d|f(x)|$, [`joint`](ChargeLimit/Bulk/Test.lean) gives

\[
 |(T-T_{<})(f)|
 \le 3^d M \left(\int (1+\|x\|)^{-d}\,dx\right)
         e^{-q}B_\ell(Z).
\]

This bound is uniform on bounded subsets of the joint Schwartz space.
It also applies before imposing the time ordering of the target tests.
The vacuum fraction $s$ on $A_q^c$ obeys $1-e^{-q}\le s\le1$.
Consequently the [fully normalized restricted integral](ChargeLimit/Bulk/Read.lean)
is $T_{<}/s$, with the vacuum restricted to exactly the same region.
The restricted Berezin [denominator is nonzero](ChargeLimit/Bulk/Normalize.lean)
for $q>0$ in the stated range of $\beta$.

## One event for every order

For any `Ordered.Regulators.Scaling` path put

\[
 g_n=\log\left(1+\sum_{l,m}|Z_{n,lm}|b(m)\right).
\]

Choose any $q_n$ such that $q_n-k g_n\to+\infty$ for every fixed
$k\ge0$. In particular [`fallback` and `standard`](ChargeLimit/Bulk/Fits.lean)
prove the following two choices.

* $q_n=V_n+N_n g_n$ always works, regardless of the growth of the mixing.
  The retained action density need not go to zero for this choice.
* $q_n=V_n$ works when $g_n=o(V_n)$. This gives a common region of
  vanishing mean action density for all orders.

The error $T-T_{<}$ goes to zero [in the strong dual](ChargeLimit/Bulk/Strong.lean)
at each arity. The fraction $s$ tends to one. For any test and finite
candidate value $u$, [`equivalence`](ChargeLimit/Bulk/Equivalence.lean) proves

\[
      T_n(f)\longrightarrow u
      \quad\Longleftrightarrow\quad
      T_{<,n}(f)/s_n\longrightarrow u.
\]

This last statement uses multiplication or division by a scalar tending
to one. It does not presume a uniform bound on the original correlations.

[`Bulk.criterion`](ChargeLimit/Bulk/Criterion.lean) inserts the first
choice into the [six-entry criterion](ONEFIELD.md) and proves an
equivalence to the unchanged `Paper.SuperYangMills`. The probability
law of scalar moments, local moment conditions, ergodicity, running,
sector integrability, all-order restricted limits and finite batch
tests remain to be supplied. The proof removes the discarded event
from that problem. It does not by itself establish the continuum theory.
