# A contact limit detected by one compact test

[Guide](README.md) · [Chiral pair matrices](PLAQUETTES.md) · [Finite contraction formula](CONTACTS.md) · [Scalar subtractions](SUBTRACTION.md) · [Proof audit](VERIFY.md)

For one channel of the massless adjoint-overlap theory, the existence
and the value of the limit in the **strong dual of joint Schwartz
space** reduce to a single scalar question. The test is independent
of the cutoff, the volume, the coupling and the field normalization.
Strict time ordering by itself misses this question.

## Exact classification

Keep the pair $\ell=(F_{ik}\lambda_0,F_{ik}\lambda_1)$ of
[the finite calculation](CONTACTS.md). Use scalar mixing $Z=z\,1$.
For a torus with the mod-four index property and the stated smooth
cutoff, write $d_{ik}$ for the normalized expectation of the squared
plaquette field strength at the origin. Set

\[
 A=z^2 a^4 d_{ik},\qquad
 Q_{N,a}(g)=a^4\sum_{x\in\Lambda_N}g(p_x),\qquad
 \Delta(f)=\int_{\mathbb R^4} f(y,y)\,dy .
\]

At **each** cutoff the literal answer on a joint test $f$ is
$A Q_{N,a}(y\mapsto f(y,y))$. The two signs from crossing the
antiperiodic seam cancel, so $d_{ik}$ is independent of the
basepoint. This uses the
[Step 17 finite translations by Renko6626 with Native Astra](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fd26954ee2b6e3424c842354ce74dcf548b4fb8f/n1/research/overlap_actual_source_20261231/translation)
with [pinned sources](VERIFY.md). The square is $z^2$, with no
complex conjugation. See
[`measured_constant`](ChargeLimit/ContactTranslate.lean) and
[`scaled`](ChargeLimit/ContactScale.lean).

Consider a nontrivial filter along which $a>0$ eventually, $a\to0$
and $Na\to\infty$, with a fixed admissible cutoff and the index
window eventually. Allow both $\beta$ and $z$ to vary. The following
statements are equivalent.

1. The answers converge on the one
   [compact probe](ChargeLimit/CubeProbe.lean) $\varphi(x)\varphi(y)$,
   with $\varphi$ a fixed real smooth bump equal to one at zero.
2. $A$ has a finite complex limit $b$.
3. The answers converge uniformly on every bounded subset of joint
   Schwartz space to $b\Delta$.
4. The answers converge pointwise on all joint Schwartz tests.

The probe has $\Delta(\varphi\otimes\varphi)=\int\varphi^2>0$.
The ratio of its limiting answer to this integral gives $b$.
[`Protected.detect` and `probe_iff`](ChargeLimit/ContactDistribution.lean)
give the pointwise criterion.
[`Protected.strong` and `classify`](ChargeLimit/ContactStrong.lean)
use the strong topology on continuous linear maps and determine all
possible limits. In particular no normal derivatives of $\Delta$
occur in a convergent unsubtracted sequence of this form.
For $i\ne k$, $0<d_{ik}\le10^{-6}$, so $z^2a^4\to0$ suffices
for a zero limit, including the bare normalization $z=1$.
[The thermal scale](LOCALCOST.md) gives a necessary and sufficient
condition in bare variables when $\beta\to\infty$ and $\log\beta/N^4$
is bounded.

## What can vary on one bare trajectory

Specify any positive spacings tending to zero, any couplings tending
to $+\infty$ and any nonnegative lengths $t_n\to+\infty$.
[`trajectories`](ChargeLimit/ContactTune.lean) constructs one cutoff
and one sequence of periods with $N_n a_n>t_n$ and
$N_n a_n-t_n\to0$. The partition function is nonzero at every step.
On this very trajectory, for any **selected** $i\ne k$ and arbitrary
complex sequence $b_n$, one can choose a graded scalar mixing with
$A_n=b_n$. The ingredients are strict positivity of $d_{ik}$ and
[a square root in $\mathbb C$](ChargeLimit/ContactFreedom.lean).

* Constant $b_n=b$ gives the strong limit $b\Delta$ for every $b$.
* Taking $b_n=(-1)^n$ prevents even Cauchy convergence on the compact
  probe. See [`Channel.criterion` and `obstruction`](ChargeLimit/ContactChannel.lean).
* In both cases the literal answers on **all** strictly ordered tests
  in this channel and the simultaneous contraction on **all** joint
  tests in this channel are exactly zero at every step.

This varies the normalization of the fields. It gives no equality
of the *other* channels as $z$ changes. It imposes no physical
renormalization condition, and it gives no counterexample to the
article target. At fixed $Z$ the two prescriptions of
[the contact law](CONTACTS.md) already agree on the ordered chamber
in every channel. A conclusion about a particular contact prescription
needs information beyond that equality.

## The joint quadrature bound

The analytic estimate applies at every order $r$, including zero.
Use the product sup norm of Euclidean four-vectors on $X=(\mathbb
R^4)^r$, $d=\dim_{\mathbb R} X+1$ and $j\ge0$. Put
$M_r=\int_X(1+\|x\|)^{-d}\,dx$ and
$P_{d,j}=2^{d+j}\sup_{p\le d+j,\,q\le1}p_{p,q}$, with the
mathlib Schwartz seminorms. For $0<a\le1$ the actual centered
representatives in the target satisfy

\[
 \left| a^{4r}\sum_{\mathbf x} f(p_{\mathbf x})-\int_X f\right|
 \le \left(2\cdot 3^d a+\left(\frac{2}{Na}\right)^j\right)
        P_{d,j}(f) M_r .
\]

The proof partitions the sampled region into
[half-open cells](ChargeLimit/CubeMeasure.lean) of volume $a^{4r}$.
[The coverage lemma](ChargeLimit/CubeCoverage.lean) handles the
choice at the seam. A missing point must satisfy
$Na\le2(\|x\|+a)$. Inside a cell the displacement has norm at most
$2a$, independently of the number of slots.
[`estimate`](ChargeLimit/CubeIntegral.lean) integrates
[the pointwise bound](ChargeLimit/CubeEstimate.lean).
Any $j>0$ gives convergence even for
[moving tests with a common seminorm bound](ChargeLimit/CubeLimits.lean).
[`Scaling.strong` and `along`](ChargeLimit/CubeStrong.lean)
give strong convergence, also after continuous linear pullback.
[Repeating a surjective pattern of slots](ChargeLimit/CubePullback.lean)
gives such a pullback for partial diagonals and in particular for
$\Delta$.


[The higher-order estimate and subtraction criterion](SUBTRACTION.md)
allow arbitrary mesh orders and characterize the growth restriction
on the diagonal coefficient when it is allowed to diverge.
