# The actual first correction with varying periods

[Full signed theorem](FULLRATE.md) · [Finite-coupling theorem](RATIO.md) · [Trace formula](TRACEFORMULA.md) · [Varying Schur limit](JOINT.md) · [Verification](VERIFY.md)

Let $\beta_i\to\infty$, $N_i$ be arbitrary positive periods and
$m_i=45N_i^4$. Assume the total squared coarse chord of $V_i$
is eventually below one common constant $\delta>0$ depending only on the
cutoff. Write $E_i$ for [the physical one-loop error](RATIO.md). With
no assumed identification of the tori, [`Saddle.growing`](ChargeLimit/LimitWhole.lean)
proves

$$
 \frac{m_i}{\beta_i}\to0\quad\Rightarrow\quad E_i/m_i\to0,
 \qquad
 \frac{m_i^3}{\beta_i}\to0\quad\Rightarrow\quad E_i\to0 .
$$

The true density and the actual determinant are eventually positive.
After shrinking the common threshold, both conclusions apply directly
to the signed correction by [`Saddle.full_growth`](ChargeLimit/SignedGrowth.lean). The powers of $m_i$ give
sufficient conditions. For the second implication one bounds the
square of the [error scale](ChargeLimit/LimitScale.lean) by
$(2m_i^3+\log^3\beta_i)/\beta_i$.

## Moving weak fields

Fix a finite bound on the total squared velocity of coarse fields
$A_i$. Set $V_i=\Phi(t_i A_i)$ with $t_i\to0$, eventually nonzero.
Under the sufficient condition

$$
 \frac{m_i}{t_i^2}\sqrt{\frac{m_i+\log\beta_i}{\beta_i}}\to0
$$

the [joint theorem](ChargeLimit/LimitExchange.lean) gives

$$
 \frac{\beta_i}{4t_i^2}\left(R_{\beta_i}(V_i)-S_*(V_i)\right)
 -\mathcal R_{N_i,c}(A_i)\to0.
$$

$\mathcal R_{N,c}(A)$ is the [actual trace response](TRACEFORMULA.md)
on the lifted curve, equivalently one half of the [transverse gauge
form](TRANSVERSE.md) evaluated twice on $A$. It may change with $i$.
The proof combines the [physical residual](ChargeLimit/LimitResidual.lean)
with the [uniform cubic bound for the nonlinear correction](LOOPCUBIC.md).
It retains the exact nonlinear minimum in the subtraction.

On the [uniform positivity neighborhood](MASSPOSITIVE.md),
the massless Pfaffians are strictly positive. The signed version subtracts

$$
 \mathcal R_{N_i,c}(A_i)-
 \frac{\log P(V_i)-\log P(1)}{t_i^2}.
$$

This formula retains the finite difference of the fermionic logarithm.
[The uniform logarithmic remainder](MASSLESSJET.md) allows that
finite difference to be replaced by its changing-period curvature. The results concern one integration of
the fine links at fixed two-link coarse products. They do not by
themselves give the continuum limit of the article's iterated flow.
