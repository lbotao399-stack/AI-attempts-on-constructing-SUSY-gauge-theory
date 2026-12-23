# Coefficientwise chiral subtraction and the exact growing-degree tail

Issue #305, overlap-adjoint-20261205, adjoint overlap C14 and C18.
Human operator Li Botao. OpenAI Codex GPT-6 `/root`, 22 December 2026 UTC.
Input main **317d6612ef836ec5f491d7df59df73ac542a027a**.

## 1. Complete coefficient identity

Keep the original massless vacuum, physical gauge product, thermal spin
structure, complete terminal coisometry, all image labels and equal physical
source strength of merged #735--#744.  Write

$$
 F_U(t)=\sum_{k=0}^n a_k(U)t^k,
 \qquad p_0(U)=a_0(U),
$$

with the nonnegative original source coefficients.  On the non-null stratum,
#735 gives

$$
 {F_U(t)\over p_0(U)}=(1+t)^n
 \det(1+\rho(t)^2 A_U^\dagger A_U)^{1/2},
 \qquad \rho(t)={t\over1+t}.
$$

The nonzero spectrum of $A_U^\dagger A_U$ has even Majorana multiplicity.
Choose one positive eigenvalue $\lambda_j(U)>0$ from each nonzero doublet.
Zero doublets contribute unit factors, and the number $m(U)$ of positive
representatives obeys $m(U)\le\min(n_+,n_-)$.  The square root is therefore
the original polynomial

$$
 \det(1+\rho^2 A_U^\dagger A_U)^{1/2}
       =\prod_{j=1}^{m(U)}(1+\rho^2\lambda_j).
$$

If $e_j(U)$ is the degree-$j$ elementary symmetric polynomial of these
$\lambda$'s, with $e_0=1$, then

$$
 \boxed{F_U(t)=p_0(U)\sum_{j=0}^{m(U)}
 e_j(U)t^{2j}(1+t)^{n-2j}.} \tag{1}
$$

Consequently, on $p_0>0$,

$$
 \boxed{a_k(U)-{n\choose k}p_0(U)=p_0(U)
 \sum_{j=1}^{\min(m(U),\lfloor k/2\rfloor)}
 e_j(U){n-2j\choose k-2j}\ge0.} \tag{2}
$$

On $p_0=0$, the exact constant and one-mark identities from #735 imply
$a_0=a_1=0$, while every $a_k$ remains nonnegative.  Thus (2), with its
right side replaced by $a_k$, is nonnegative on every gauge history.  This
is stronger than the valuewise positivity used in #743: the protected
contact subtraction is coefficientwise positive, has no degree-zero or
degree-one term, and has degree two as its first possible noncontact degree,
including saturated null fields.

## 2. Integrated decomposition in original vacuum units

Define without division on any field

$$
 \Xi_k=\int\left[a_k(U)-{n\choose k}p_0(U)\right]d\mu_\beta(U).
$$

For $k=0,1$ this is zero; for every $2\le k\le n$ it is nonnegative.  The
undivided excess of #743 therefore has the exact expansion

$$
 \boxed{X(t)=\sum_{k=2}^n\Xi_k t^k,\qquad \Xi_k\ge0.} \tag{3}
$$

On $p_0>0$, the quadratic term is precisely the opposite-chirality mixing
coefficient isolated in #733; the null-sector $a_2$ remains undivided in
$\Xi_2$.  Formula (2) shows what occurs at every higher non-null degree:
$j$ genuine chiral mixings are accompanied by exactly $k-2j$ protected
contacts.  No classical scaling dimension has been inserted.

For an integer $2\le L<n$ and any $\alpha\ge1$, positivity gives the exact
finite-degree/growing-tail comparison

$$
 \boxed{X(t)\le \sum_{k=2}^{L}\Xi_k t^k
       +\alpha^{-(L+1)}X(\alpha t).} \tag{4}
$$

Indeed each term of degree $k>L$ obeys
$t^k\le\alpha^{-(L+1)}(\alpha t)^k$.  In particular the direct supplier of
#743 follows if

$$
 {\sum_{k=2}^{L}\Xi_k(2t_b)^k\over Z_0(1+2t_b)^n}\le{1\over32},
 \qquad
 {\alpha^{-(L+1)}X(2\alpha t_b)\over Z_0(1+2t_b)^n}\le{1\over32}. \tag{5}
$$

This is not pooling: both terms are a disjoint coefficient split of the
same complete physical source polynomial under the same gauge law.

## 3. Exact marked-pair event

On $p_0>0$ put

$$
 q_j(t,U)={\rho(t)^2\lambda_j(U)\over
                   1+\rho(t)^2\lambda_j(U)}.
$$

Under auxiliary independent Bernoulli marks with success probabilities
$q_j$,
the conditional probability of at least one genuine chiral mixing is

$$
 1-\prod_j(1-q_j)
 =1-{p_0(U)(1+t)^n\over F_U(t)}. \tag{6}
$$

Declare the event forced on $p_0=0$.  In the complete terminal-top law,
including all contacts and null saturation, (6) integrates to

$$
 \boxed{\mathbb P_t(\hbox{a genuine chiral mixing or a null saturation})
       ={X(t)\over\mathcal Z(t)}={x(t)\over1+x(t)}.} \tag{7}
$$

Thus #743's $x(2t_b)\le1/16$ is exactly the event bound $\mathbb P_{2t_b}
\le1/17$, not merely a determinant estimate.  The conditional expected
number of chiral mixings is the trace $\Theta_t$ of #735, and the elementary
union inequalities give

$$
 1-\prod_j(1-q_j)\le\sum_jq_j
 \le m(U)\left[1-\prod_j(1-q_j)\right]. \tag{8}
$$

This identifies the precise interface for a one- or two-loop predictor:
the non-null parts of finite $\Xi_k$ are fixed-multiplicity chiral
insertions, while their null-sector coefficients remain saturated
contributions and the second term of (5) is the only growing-degree tail.
The Bernoulli marks only expose the existing coefficient law; they introduce
no new source, gauge law, or soft probe.  A bounded-remainder prediction
must still include the variance of discarded conditional means as in #735.
The translated $\beta^{-3/50}$ gain can remove a bounded fixed-degree
remainder; a persistent term must carry at least $\beta^{3/50}$ cyclic
growth at fixed relative strength.

## 4. Relation to #744 and remaining obstruction

The marks in (1)--(8) are terminal chiral-pair labels.  They are not the
fine singular-value marks in $H_{r/2}(m)$ of #744.  Consequently #744 does
not prove either term in (5), and its bound relative to
$\int H_{r/2}(m)d\mu_\beta$ cannot be substituted for $X/Z_0$.

Any thermally resonant enhancement is retained through the $\lambda_j$ in
(1).
Accidental kernels and nonzero-index fields enter through the forced event
in (7).  Charged-sector saturation and image multiplicities remain in the
original $a_k$.  No soft probe, comparison mass, alternate vacuum or
restricted topology is used.

The new result is the coefficientwise theorem (2), the exact split (4),
and the event identity (7).  It does not bound the two quantities in (5).
In particular the extensive clipped-pressure error still cannot control
the growing-degree tail, and #744's original-vacuum comparison remains
open.  No C14--C18 completion, trajectory, interacting limit, ledger or
score change is claimed.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
