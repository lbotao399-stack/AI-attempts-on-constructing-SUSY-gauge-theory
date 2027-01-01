# The logarithmic cost of integrating one compact fiber

[Construction](CONSTRUCTION.md) · [Exact translated density](LOCALHAAR.md) · [Volume-uniform concentration](GIBBS.md) · [Integrated comparison](COLD.md) · [Verification](VERIFY.md)

Let $P$ be the maximum cutoff Wilson weight on the fine fiber,
$D$ its conditional Haar integral and $m=45N^4$ the number of free
$\mathrm{SU}(2)$ links. For any fixed article cutoff there are
$\varepsilon,K,\beta_0>0$, independent of $N$, such that for
$\beta\ge\beta_0$ and $\sum_e\|V_e-1\|_{\rm op}^2<\varepsilon$
both $P,D$ are positive and

$$
 \left|\frac{\log P-\log D}{m}-\frac32\log\beta\right|\le K.
$$

This is [`Gibbs.entropy`](ChargeLimit/VolumePartition.lean).
[`entropy_limit`](ChargeLimit/VolumeLimit.lean) proves convergence
of $(\log P-\log D)/(m\log\beta)$ to $3/2$ with arbitrary varying
period and boundary in the given domain. The estimate retains an
additive error of order $m$ before division by $m$.

## Why the intrinsic dimension enters

For $p(r)$ the normalized Haar mass of the open operator-chord ball,
[`Volume.cubic_mass`](ChargeLimit/VolumeLower.lean) proves
$l r^3\le p(r)\le u r^3$ at small positive radii with $l,u>0$.
The ambient matrix dimension used earlier for doubling is irrelevant
to this power.

* Integrate the incidence relation
  $\|g-\mathrm{link}(v)\|_{\rm op}<r$, $\|v\|_\infty<a$ against
  Haar on $g$ and additive Haar on the three real coordinates $v$.
  By [translation and Tonelli](ChargeLimit/VolumePair.lean) the result
  is $p(r)$ times the volume of the parameter ball.
* At fixed $g$ the [coordinate section](ChargeLimit/VolumeUpper.lean)
  lies in the ball of radius $Jr$ about $\log g$ by local readback.
  On a smaller fixed group cap of positive measure the section
  [contains](ChargeLimit/VolumeLower.lean) a ball of radius $r/K$
  by the forward Lipschitz estimate.
* [Additive Haar scaling](ChargeLimit/VolumeScale.lean) cancels all
  auxiliary normalizations. At $\beta r^2=1$ this gives
  $\log p(r)=-\tfrac32\log\beta+O(1)$, which combines with the
  [full partition bounds](GIBBS.md).

This argument identifies the leading logarithm and does not evaluate
the bounded remainder.
