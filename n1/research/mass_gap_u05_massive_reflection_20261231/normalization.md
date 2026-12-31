# The same positive sea on both sides

Fix the period index $i$. Write $a=a_N$, $n=L_i/a$,
$\beta=\beta_{iN}$, $m=m_{iN}$ and $p=6n^4$. There are $2p$ slots.
The cutoff limit is at fixed $L_i$. The physical mass is $m/a$.
The trajectory already requires $(m/a)\beta^K\to0$ for every fixed
nonnegative integer $K$. Consequently $m/a\to0$ and $m\to0$.
[Floor](Residual.lean) asks for some $j$ such that $a^j\le m$
eventually. Then $0<m<1$ on a tail and $1/m$ grows at most
polynomially. The exponent and onset may depend on the period.

## The obstruction and the available window

For $m=a\rho$, $0\le\rho$ and $a\le\rho^2$ eventually,
[Residual.square](CommonScale.lean) gives the floor with $j=2$.
The earlier lower bound has exponent at least $6n^4m^2/199$
in the comparison with zero. At fixed physical side this is at
least $6L_i^4/(199a)$. In particular [Residual.fast](CommonScale.lean)
proves, for each fixed $k$, eventually
$$
 a^{-k}|Z(0)| < |Z(m)|.
$$
The statement uses a strict inequality of products so that the
proof needs no division by $Z(0)$. The old
[reference condition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/README.md) at this moving mass is
impossible. This is a restriction on a method of bounding a ratio.
It says nothing by itself about convergence of normalized local
expectations or about smaller comparison masses.

[rootSchedule](Schedule.lean) takes $\rho=\sqrt a$. For the
fundamental trajectory condition the [logarithmic running](SmallBeta.lean)
gives $\sqrt a\,\beta^K\to0$. The proof retains the spacing,
geometry and coupling arrays. The construction at an arbitrary
positive floor does not require this example.

## Change the active insertion before ordering

[restore](Restore.lean) puts the given renormalization coefficients
on the actual trajectory, including all their scale dependence.
Its input has a massless *type*. The coefficients can depend on
both indices. No claim about choosing them by renormalization is
hidden in the conversion.

The positive endpoint reads a joined product of two half words.
Stretch every active generator by $r=\sqrt{1-m}$ on **each half
before joining and ordering**. This operation preserves the
[support and physical transformation rules](ScaledSupport.lean).
It commutes with the [gauge and reflection maps](Dilation.lean).
The two equal elementary factors give $1-m$ in a contraction.
The half insertions include the scalar and all internal ordering
terms. Multiplying an already contracted answer by $r$ to the
power of its external degree would miss terms.

[join_restore](Join.lean) identifies this modified positive-end
reading exactly with the soft insertion at $m$ times its vacuum
scalar. It uses $m<1$ for the inverse rescaling. The separate
sharp-to-soft estimate below also covers the endpoint $m=1$.

## Uniform comparison through a singular endpoint

Write $P(U)=\sum_w c_w(U)w$ in the free algebra and define
$$
 W_m(P,U)=\sum_w |c_w(U)|m^{-|w|/2},\qquad
 E_m(P,U)=|\operatorname{vac}_m(U)|\,W_m(P,U).
$$
Fix an admissible background. Compare the sharp insertion at any
$0\le t\le m$ with a heat approximation at that same $t$. The
[segment calculation](SegmentError.lean) controls minors using
the **mass $m$** positive floor. A zero mode at $t=0$ is allowed.
For heat time $u\ge0$, a sufficiently deep trace cutoff $d$
and $z=p e^{-u}/m$ with $10z\le1$, the
[heat envelope](HeatEnvelope.lean) gives
$$
 |P_{\rm soft,weighted}(U;t)-P_{\rm sharp}(U;t)|
 \le 14z E_m(P,U).
$$
This includes the trace weight. [Integration](SeaError.lean)
discards the complementary backgrounds where the gauge density
vanishes. At $t=m$ the reference vacuum is exactly the sharp
vacuum of interest. Its modulus integrates without sign loss in
the chosen Majorana convention. In particular,
[own_bound](MovingMatter.lean) bounds the normalized expectation
by any uniform bound for $W_m$.

## A common heat time

[ActualJets](ActualJets.lean) controls the actual mean values
on one-point jets under the polynomial floor. The
[profile](Profile.lean), [active powers](ActivePowers.lean) and
[placed packet cost](OwnCost.lean) use polynomial coefficients
for a fixed number of fields. A fixed-degree product contributes
only a fixed number of powers of $m^{-1/2}$.
For any finite family and fixed accuracy, the [clock](Clock.lean)
therefore works for all sufficiently large fixed integers $\ell$
and then all sufficiently large cutoffs with
$$
 u=\ell\log(1/a),\qquad d=\lceil16u\rceil+1.
$$
It covers the vacuum and every pair of packet entries at once.
The [vacuum factor](VacuumFactor.lean) is real, strictly positive
and at most two at the stated relative accuracy. This allows
comparison of normalized quadratic forms using the actual
denominator. Nothing here supplies uniformity in the number of
fields or in the period.
