# Local axial contractions with the fluctuating index retained

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap B08.5 and C15. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the marginal logarithm (4)–(5)](overlap_hard_correlations_action_dec24.md)
through **6ba660205cd41b42b9a228696fb213a382939eb8** at $m=0$.
Keep all index sectors, setting only the independent fine
source $\eta$ to zero in this identity.

## 1. The index against local tests

Use [the circle and index §1](overlap_quartic_chiral_flow_dec16.md),
blob **24fef9ec8209735db10dbd906036687f6563d36f**.
With the original grading $\gamma$ on each space write
$$
 \begin{aligned}
 A&=2(1-QG_0Q^T),\qquad A^TC'=C'A,\qquad A^\dagger=\gamma A\gamma,\\
 A\gamma A&=(\gamma A+A\gamma)/2,\qquad
 \nu=\operatorname{Tr}\gamma(1-D)=-\operatorname{Tr}\gamma A .
 \end{aligned}
$$
In particular $\nu$ is constant along every continuous
change staying on the positive support. For any fixed
nonempty list $F_1,\ldots,F_r$ of [jets §2](overlap_hard_correlations_jets_dec24.md),
with $D_*$ the diameter of their locations, one has
$$
 \boxed{\displaystyle
  \|\operatorname{cum}_c(\nu,F_1,\ldots,F_r)\|_p
      \le C_{p,r} e^{-c_{p,r}\beta^{2/3}-c_{p,r}D_*}.}             \tag{1}
$$
This also holds with any fixed list of ordered coarse
derivatives on the cumulant, including their cells in the
diameter. There is no assertion that the mean of $\nu$
on a prescribed coarse fiber is zero.

First take the covariance of $\nu$ with any fixed product
of the $F$ entries. In [the two-history argument §1](overlap_hard_correlations_covariance_dec24.md)
the index is constant on each product of balls at fixed
signs. The two single-history covariances vanish. By
[kernel differences (2)](overlap_hard_correlations_kernels_dec24.md)
summed over the diagonal blocks in $\operatorname{Tr}\gamma A$,
a swap on $I_i$ has cost at most $C|I_i|$ in the index.
It suffices to use weight one on all cells on its side
of the flip estimate. The other side has a fixed finite
sum of exponentially localized weights with the random
constants of covariance §3. After Hölder, use
[signs (5)](overlap_hard_correlations_signs_dec24.md).
Summing the exponential in the connected-pair distance
over the index cell costs a constant independent of
volume. This proves $C_{p,r}e^{-c_{p,r}\beta^{2/3}}$
for this covariance. In the cumulant expansion center
$\nu$ by its conditional mean. The block containing
$\nu$ is such a covariance, and the other blocks have
bounded fixed moments. This gives the same estimate
for the entire cumulant.

For the spatial estimate expand $\nu$ by the diagonal
trace. [Trees (1)](overlap_hard_correlations_trees_dec24.md)
sums its added location with half the decay left to
bound $D_*$. Take the geometric mean of the two bounds.
Coarse differentiation uses the insertion rule of
action §1, with zero ordinary derivative on $\nu$.
This is valid on the support by continuity and integer
values, and on extending the differentiated integrands
by zero by jets §4. Any fixed additional powers of $\beta$
are absorbed in the first exponential. This proves (1).
Simply bounding the covariance by an index norm would
lose a volume factor.

## 2. All retained degrees of the logarithmic identity

As in the chiral sum rule, use $\chi=\sqrt{s_3}\psi$,
$s_3=2/3$, just to read the coefficients of (1) in the
target. In these field slots let
$$
 q=\psi^T C'A\psi/2,\qquad F=\log E_c e^q,\qquad
 \mathcal T=(\gamma C'^{-1})^{ij}\partial_i\partial_j .
$$
Here $\partial_i$ denotes the original left Grassmann
derivative in slot $i$. Write $\mathcal S$ for the
derivative at zero of substitution
$\psi\mapsto e^{t\gamma}\psi$. The following identity
holds coefficientwise:
$$
 \boxed{\displaystyle
 \mathcal T F+\mathcal S F+
   (\gamma C'^{-1})^{ij}(\partial_i F)(\partial_j F)
    =-E_c\nu-\frac{E_c[(\nu-E_c\nu)e^q]}{E_c e^q}.}                 \tag{2}
$$
In fact $\mathcal T q=\operatorname{Tr}\gamma A=-\nu$.
The term of the second derivative of $e^q$ hitting
the exponential twice gives, after dividing by $e^q$,
$$
  (\gamma C'^{-1})^{ij}(\partial_i q)(\partial_j q)
   =-\psi^T C' A\gamma A\psi=-\mathcal S q.
$$
Thus $(\mathcal T+\mathcal S)e^q=-\nu e^q$.
Average and use the same left product rule on $e^F$.
This proves (2) over the actual mixture. The inverse
on its right has body one.

At each degree $2r\ge2$ the last quotient has ordered
coefficients given by the signed pairing sum of
$\operatorname{cum}_c(\nu,(C'A)_{i_1 j_1},\ldots,(C'A)_{i_r j_r})$,
as follows by inserting a commuting parameter for the
index in the log. Thus with any fixed coarse derivatives
these coefficients satisfy (1), without a separate
sector restriction. Each contraction on the left is
itself absolutely summable in the contracted site with
an exponential in the external diameter by action (4).
In detail, $\mathcal T F_{2r+2}$ costs $C\beta^{-r}$
with this decay. The product on the left contracts
degrees $2l,2(r+1-l)$, $1\le l\le r$, and costs
$C\beta^{1-r}$ by Hölder and the shared contracted
site. Here $F_k$ means its degree $k$ part.

## 3. The quadratic and the traced quartic separately

Put $M=E_c A$ and $V=\operatorname{Re}M-M^\dagger M$.
As in [the quartic sum rule (3)](overlap_quartic_chiral_flow_dec16.md),
the degree two identity is
$$
 \begin{aligned}
 V&=E_c[(A-M)^\dagger(A-M)],\\
 \mathcal T F_4&=-\psi^T C'\gamma V\psi
                 -\tfrac12\psi^TC'\operatorname{Cov}_c(\nu,A)\psi .
 \end{aligned}                                                       \tag{3}
$$
Equation (1) now controls the second term by itself.
The leading matrix of the first term follows by
[trees (4)–(5)](overlap_hard_correlations_trees_dec24.md).
Use real hard derivatives in the next display and
the transported inverse of jets (1). For each pair
of retained cells $x,y$,
$$
 \boxed{\displaystyle
 \left\|\left[
   \beta V-(E_c\partial_i A)^\dagger
                (K^0)^{ij}_{\rm inv}(E_c\partial_j A)
             \right]_{xy}\right\|_{L^p({\rm HS})}
       \le C_p\beta^{-\epsilon/2}e^{-c_p d(x,y)}.}                  \tag{4}
$$
Use $\operatorname{Cov}_c(\overline{A_{zu}},A_{zv})$
in the sum over all slots $z$ for $V_{uv}$, then sum
the exponential error. The leading matrix is positive.
Both (3) and (4) concern the Wilsonian logarithm at
the first physical step. The smallness of the connected
index insertion does not remove the scalar $-E_c\nu$
or assert a vanishing global anomaly.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
