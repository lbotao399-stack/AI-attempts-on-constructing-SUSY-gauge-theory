# A finite-coupling error bound for the physical one-loop term

[Signed estimate](FULLRATE.md) · [Construction](CONSTRUCTION.md) · [Varying periods](GROWING.md) · [Model](SADDLE.md) · [Gaussian comparison](BOX.md) · [Determinant](DETERMINANT.md) · [Verification](VERIFY.md)

Let $m=45N^4$, let $R_\beta(V)$ be the actual coarse Wilson log ratio
with the paper's $4/\beta$ normalization, and let $S_*(V)$ be the
global constrained minimum of the Wilson action. Set

$$
 B(V)=\tfrac12\log\det H_V-\log q_V(1),\qquad
 E_\beta(V)=\tfrac{\beta}{4}\big(R_\beta(V)-S_*(V)\big)-[B(V)-B(1)] .
$$

$H_V$ is the real Hessian on the $3m$ independent angles **at the actual
anchored minimum**. Its phase is the Wilson action divided by four.
$q_V$ is the product cutoff in the same translated fiber.
[`Saddle.quantitative`](ChargeLimit/RatioBound.lean) proves the following.

For each admissible cutoff there are constants $\delta,r,K>0$ independent
of $N$ and a common threshold for $\beta$. Above that threshold, if the
total squared coarse chord is below $\delta$ and
$w=\sqrt{(m+\log\beta)/\beta}\le r$, then

$$
 \boxed{\quad |E_\beta(V)|\le K m\sqrt{(m+\log\beta)/\beta}.\quad}
$$

The Wilson density and Hessian determinant are strictly positive there.
If the real massless gluino integral $P(V)$ is positive, the signed
density is positive too. Replacing $R_\beta$ by the actual massless
coarse log ratio and $B$ by $B-\log P$ gives **exactly the same
remainder**, by [`Saddle.cancel`](ChargeLimit/RatioSubtract.lean).
No uniform lower bound on $P$ is assumed for this equality. The condition
$P(V)>0$ must be checked wherever the signed conclusion is used.

## Derivation

* The [vacuum calculation](ChargeLimit/RatioVacuum.lean) combines the
  exact maximizing value there with the [entropy theorem](VOLUME.md).
  The logarithm of the scaled integral is within $O(m)$ of a reference
  independent of $\beta$. The [classical bound](COLD.md) extends this
  [estimate to every small boundary](ChargeLimit/RatioEnvelope.lean).
* Comparing the two inverse couplings $\beta$ and $\beta/4$ now proves
  [the whole-fiber inequality](ChargeLimit/RatioScale.lean) in the
  quantitative Laplace theorem. This step avoids a bound that would
  lose an extra $m\log\beta$ in the tail exponent.
* The [common comparison](ChargeLimit/RatioCommon.lean) uses the same
  Haar window for every boundary at fixed $N,\rho$. The central Haar
  factor and the standard real Gaussian mass cancel exactly in the
  [subtraction](ChargeLimit/RatioSubtract.lean). In particular no
  dimension-dependent multiplicative constant remains outside the
  displayed error.
* The finer [adjustable estimate](ChargeLimit/RatioEstimate.lean) gives

$$
 |E_\beta(V)|\le a m\rho + 4\exp(bm-d\beta\rho^2)
$$

  for $0<\rho\le r_0$ and $\exp(bm-d\beta\rho^2)\le1/2$.
  Taking $\rho=\sqrt{(b+1)/d}\,w$ bounds the exponential by $1/\beta$,
  as proved in [the scale lemmas](ChargeLimit/RatioWidth.lean).
  All constants are existential. No numerical threshold for $\beta$
  or control under iteration of this renormalization step is claimed.
