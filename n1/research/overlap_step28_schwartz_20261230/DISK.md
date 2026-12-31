# A uniform exponential moment for vacuum deficits

[Guide](README.md) · [Selection from current measurements](MEASURED.md) · [Selection theorem](SELECTION.md)

## Result

[`Selection.Trial.zero`](ChargeLimit/ScalarSelection.lean) implements
the selection theorem with no integral estimate among its inputs.
This removes the exponential moment and energy integrability premises
when holomorphic estimates are available. The log-derivative equation,
ratio cap, volume match, first boxes and bounded-deficit sign are as in
[`Matching`](ChargeLimit/MatchedVolumes.lean) and
[`Sign`](ChargeLimit/DeficitSign.lean).

Here is the [analytic input](ChargeLimit/ScalarControl.lean) for an
individual box. Choose $R>0$, a point $c\in\mathbb C$ with
$|x-c|\le3R$ for $x\in[a,b]$, a holomorphic scalar $f$ on the closed
disk of radius $9R$ about $c$ and numbers $M,D,V$ with $V\ge1$ and
$D\ge0$. Assume
\[
 \sup_{|z-c|\le9R}|f(z)|\le e^M,\qquad |f(c)|\ge e^{M-DV}.
\]
At points where $f(x)\ne0$, require a measurable real deficit
$H(x)\le (M-\log |f(x)|)/V$. The [volume estimate](ChargeLimit/DiskVolume.lean)
gives $f(x)\ne0$ almost everywhere and
\[
 \int_{(a,b]} e^{2\eta H(x)}\,dx \le 36R,\qquad
 \eta=\frac{1}{4(D/\log(5/4)+2)}.
\]
The energy reading needs to be measurable and satisfy
$|e(x)|\le K\exp(\eta H(x))$ off the zero set.
This proves integrability even if there is no control on the individual
zeros. $D,K,R$ are common to the boxes. The comparison point, scalar
bound $M$ and scale $V$ may vary. $V$ normalizes the scalar loss and
may differ from the volume in the ratio equation.

## Proof

Write $L_f=M-\log|f|$ and $d=\log(5/4)$. The stronger intermediate
statement [`Window.moment_bound`](ChargeLimit/DiskMoment.lean) bounds
$\int\exp(L_f/(2(n+1)))$ by $36R$ whenever $L_f(c)\le nd$.

* If there is no zero on the inner disk of radius $4R$, $L_f$ is
  nonnegative harmonic there. At distance at most $3R$ the
  [Poisson kernel](ChargeLimit/DiskHarnack.lean) is at most seven.
  Hence $\exp(L_f/(2(n+1)))\le\exp(7d/2)<3$ on an interval of length
  at most $6R$.
* For a zero $w$ of distance at most $4R$, form the [scaled divided
  difference](ChargeLimit/DiskDivide.lean)
  $g(z)=5R f(z)/(z-w)$ with its removable extension. The outer-circle
  bound persists by the maximum principle. The central absolute value
  grows by at least $5/4$, so $L_g(c)+d\le L_f(c)$. This works also for
  repeated zeros and proves termination.
* Outside the single real coordinate $\operatorname{Re}w$ and the
  negligible zero set already proved for $g$,
  \[
  L_f(x)\le L_g(x)+\log\!\left(\frac{9R}{|x-\operatorname{Re}w|}\right).
  \]
  At the induction step from $n$ to $n+1$, [convexity of the
  exponential](ChargeLimit/DiskMix.lean) bounds the new integrand
  by the mixture of the old one with
  $\sqrt{9R/|x-\operatorname{Re}w|}$, with weights
  $(n+1)/(n+2)$ and $1/(n+2)$. This last function has
  [integral](ChargeLimit/RootKernel.lean) $36R$ on the centered
  interval of radius $9R$ containing the observation interval.
  The integral constant therefore stays fixed.

Take $n=\lceil DV/d\rceil$. Since $n+1\le (D/d+2)V$, the claimed
bound follows. The proof allows nonreal zeros arbitrarily near the
observation interval and requires no zero-free strip.

## Sources and scope

The exponential-moment question comes from the [Step 30 selection
note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e34fd4259/paper/notes/vacuum-selection.tex#L49-L59).
For the logarithmic first moment, compare the November donor's
[`LogSlit`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis/LogSlit.lean).
The present proof uses the separation of the two radii to remove a
zero by ordinary division and carries the exponential estimate through
the induction.

For an independent treatment of the earlier `LatticeGap` signatures,
see Shaoyang Guo with GPT-6.3 Astra,
[`SlopeSelection`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/28cf33f0645d5dea7a336dcec5fc312a821a4e65/n1/research/overlap_energy_selection_20261231).
That work includes the physical two-box comparisons in its lattice
interface and treats clipped slopes. Here the inputs refer to a
post-limit ratio obeying a differential identity. The outputs include
a single subsequence for countably many offset schedules. The two
interfaces have different hypotheses. No equivalence or completion of
the physical estimates is asserted.
