# The iterated smooth bottom limit with a possible surviving term

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [filter (3)–(5)](overlap_charged_filter_dec25.md),
blob **c1fffdd3ea5de8bdefdbe0e2eb94baa286c2025a**
through **c2a5c0d2212d76e33c40feafff0079e4a7d4d0ef**.
We take the same fixed periods, sets at positive
separation, original centered kernel and numerical
$q_N$ as in that proof.

## 1. A common extraction inside the propagator

Fix a separated pair of closed boxes $A,B$ in
physical coordinates and use the plus-from-minus
block. In the Hilbert space of matrix entries with
squared norm integrated under $\mathbb P_0$, take
the vectors
$$
      X_N(f)=\mathbf1_{A,+}\, f(R)\,\mathbf1_{B,-}.
$$
The subscript includes chirality. We allow also
selection of first spin rows as in filter §3,
and multiplication of entries by bounded continuous
functions of their two physical positions. Fixed
spin and color component selections have norm at
most one as entry projections. A position
multiplier has norm at most its supremum. Use
inner products of the vectors taken at the
**same** field before the vacuum average. Only
the resulting scalar products will be compared
between different cutoffs.

Include the identity function $f(t)=t$, all
smooth functions supported in compact annuli
away from zero, and the smooth $f_T$ of filter §2.
A function supported in a fixed bounded interval
has the cost in filter (3) bounded by a constant
times its $C^4$ norm, by two integrations by parts
on its second derivative. Also include smooth
functions of compact support meeting zero.
Use countable dense lists on each fixed compact
support with the $C^4$ norm, the identity function,
and continuous position weights in uniform norm.
Take all joint scalar products of this countable
family on boxes from a countable basis with
separated closures, at all retained periods.
They are bounded by filter (3). A diagonal
refinement of [measures §2](overlap_charged_measures_dec25.md)
gives limits simultaneously. The stated bounds
extend them by continuity to all the functions
just described, since $t-f_T(t)$ is smooth
and compactly supported. This construction also
works with any fixed countable family of bounded
gauge restrictions multiplying the vectors, with
a specified choice at each cutoff. Positive
semidefiniteness follows on every finite list by
taking the limit of the Gram form. Quotient
the formal span by its zero seminorm and complete
to obtain a Hilbert space for these estimates.
Write $X(f)$ for the corresponding vector,
keeping the other selections fixed.
This is a Hilbert space of **estimates**, with
no time-reflection or physical-state assertion.

## 2. Removing the positive bands

At $T=1$ write $X_j=X(g_{2^j})$ for the
annuli of filter §2. The norm of every finite
sum with coefficients of modulus at most one
is bounded by a common constant by filter (4).
In particular the series is unconditionally
Cauchy. Otherwise one could choose infinitely
many disjoint finite blocks in successive
tails and coefficients of modulus at most one
so that each block vector has norm at least
some $\epsilon>0$. Give the first $m$ blocks
independent signs. The mean squared norm of
the sum is the sum of their squared norms,
at least $m\epsilon^2$, contrary to the
common bound. This proof also applies to
differences of cutoffs in dyadic transition
ranges. More explicitly, for $2^j\le T\le2^{j+1}$
the function $f_T-f_{2^j}$ is supported in
$2^j\le |t|\le2^{j+2}$. After scaling by
$2^j$ in the argument and dividing the
value by $2^j$ it has bounded derivatives
through order four. If such vectors failed
to tend uniformly to zero, take a sequence
of increasing $j$ and use the same sign
argument with these functions by the last
part of filter §2. This works also with
any bounded set of the indicated scaled
smooth cutoff profiles.

It follows in the limiting norm that
$$
 \boxed{\displaystyle
       \lim_{T\to\infty} X(f_T)=
        X(f_1)-\sum_{\substack{j\ge0\\\mathrm{bands}}} X_j .}       \tag{1}
$$
The limit is independent of the transition
profile satisfying those hypotheses. The
complement $X(t)-X(f_T)$ converges as well.
Taking scalar products proves iterated limits
for **all four** low and complementary
assignments on the two positive-height matches,
including their mixed terms. For an ordered
mixed assignment take the individual first
rows of the scaled $K C^{-1}$ and conjugate
the second row vector in the scalar product
as in filter §3. Complex position tests
can multiply one factor. The two chiralities
and reversed boxes use the same lists.
For continuous joint tests with compact
support away from the diagonal use a finite
product cover and partition of unity.

The four-slot saturated contribution is a
separate measure from [measures §3](overlap_charged_measures_dec25.md).
At each cutoff it goes entirely to the bottom
reading. Restore that limit after (1). Both
mixed terms, the complementary term and the
bottom term sum to the original value by the
finite algebra and the justified limits.
Equal-sign pairs have only their exact
saturation. The same conclusions apply to
the two fixed reference probes by using the
bounded inverse change of basis in measures §2
on the same subsequence. No local contact
prescription has changed.

For precision one may use the actual variable
$c/q_N$ instead of $c/(q_N\sqrt{1-c^2})$
in these smooth windows. For fixed $T>0$,
the cutoff $1-\chi(q_N/(cT))$ on the
singular coordinate $c>0$ corresponds to
$$
          t\big(1-\chi(\sqrt{t^2+q_N^2}/T)\big)
$$
on $R$. Its difference from $f_T$ is supported
in $T/2\le|t|\le2T$ eventually, with $C^4$
norm tending to zero, since $q_N\to0$ by
[powers (3)](overlap_charged_powers_dec25.md).
Apply filter (3). A positive multiplicative
factor on $q_N$ tending to a positive constant
just changes $T$ by that constant's inverse
in the first limit and leaves (1) unchanged.
Factors in a fixed positive compact interval
can be selected once for all periods if they
are part of the deterministic data.

This gives a fixed-period cutoff limit first,
then a shrinking smooth window in the stated
units. The vector on the right of (1) has
not been set to zero. In particular a bounded
sum of squared annular norms would not alone
bound the norm of every signed sum or justify
exchanging these two limits. No such exchange
is made. There is no result here for arbitrary
sharp jumps inside the renormalized propagator.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
