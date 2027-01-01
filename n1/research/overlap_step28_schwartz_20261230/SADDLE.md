# A common local estimate for the physical fibers

[Construction](CONSTRUCTION.md) · [Fixed-period expansion](FLUCTUATION.md) · [Exact Haar factor](HAARCOS.md) · [Verification](VERIFY.md)

[`Saddle.models`](ChargeLimit/GasModel.lean) supplies all estimates
in [`Saddle.Model`](ChargeLimit/GasData.lean) for the actual translated
Wilson integral. Fix an admissible cutoff $c$. There are positive
$\delta,r,K,M,L$ with $r\le1$, independent of the period. Let the sum
of squared coarse link chords be less than $\delta$. Write $m=45N^4$,
$A(x)$ for the Wilson energy in the fiber centered at its actual
anchored minimum, and $q(x)$ for the product cutoff in that fiber.
Use ordered coordinates $\Phi$ for the $m$ free links. Put
$Q(u)=D^2(A\circ\Phi)(0)[u,u]/2$ and $S(u)=\sum_{i,j}u_{ij}^2$.
The theorem gives the following estimates simultaneously.

* On the **whole group**, the sum of squared distances of the free
  links from the identity is at most $K(A(x)-A(1))$. The amplitude $q$
  is continuous, nonnegative, and positive at the center.
* Throughout $\|u\|_\infty\le r$ one has $q(\Phi(u))>0$ and

$$
 \left| A(\Phi(u))-A(1)-Q(u)\right|
 \le M \|u\|_\infty S(u), \qquad
 |\log q(\Phi(u))-\log q(1)|\le Lm\|u\|_\infty .
$$

The action here is the one with a single-plaquette term
$1-\operatorname{tr}(U)/2$. Its value at the minimum is
`Optimum.minimum V / 4`. The translation places a right fluctuation
on each free link. It does not require the background and the
fluctuation to commute.

## Proof in finite dimensions

The [local calculation](ChargeLimit/GasTile.lean) differentiates three
times in the second of two independent four-link boxes. All three
partial derivatives are jointly smooth, so the bound on the fixed
product of unit balls is independent of $N$. The
[embedding](ChargeLimit/GasPanel.lean) preserves $S$, contracts the
sup norm, and reads the true second derivative as a sum of local
ones. Summing the local cubic errors costs at most the six incident
plaquettes per link. The [linear term vanishes](ChargeLimit/GasCube.lean)
at the actual stationary point.

The [cutoff argument](ChargeLimit/GasActivity.lean) uses positivity
and a local Lipschitz bound for the logarithm at the pair of zero
boxes. [The finite product](ChargeLimit/GasProduct.lean) gives the
factor $m$ without dividing by a volume-independent lower bound
for the entire product. A [total-mass estimate](ChargeLimit/ColdCenter.lean)
puts the actual minimizer inside both boxes after decreasing $\delta$.
All estimates precede integration. The smallness hypothesis is on
the **total** coarse squared chord, even though the fluctuation box
is defined by a sup norm.
