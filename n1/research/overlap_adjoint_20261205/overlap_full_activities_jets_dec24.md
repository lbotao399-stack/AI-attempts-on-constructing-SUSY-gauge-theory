# Actual flat-link derivatives in the original unscaled directions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [regular (1)–(3)](overlap_full_activities_regular_dec24.md)
at **02b4bece8e83b42ad608d8767685a006d478c3b5**.
Here $b=3,9$ and $t=\beta^{-1/2}$. The uniformity below
is in the actual thermal period, spacing and $0\le m\le1$.

## 1. Coefficient identification on each finite torus

Use the direct width $b$ tree from
[the exact composition §§1–3](uv20_exact_blocking.md)
and [the comparison words §1](overlap_neutral_decay_freeze_dec24.md).
Let $V=\exp X$ on the coarse links for the **unscaled**
derivatives in this note. Let $v$ be the $n_b$ independent
hard logarithms and
$$
    S(v,X)=\tfrac12\sum_{p\ \mathrm{fine\ faces}} |1-U_p|^2.
$$
At $X=0$, zero energy requires every hard link to be
identity by the comparison words. The hard Hessian is at
least $(768b^8)^{-1}1$ by
[balls (1)](overlap_neutral_decay_balls_dec24.md).
There is a unique nearby stationary point $v^*(X)$ with
$v^*(0)=0$ by the implicit function theorem. Write
$S_*(X)=S(v^*(X),X)$ and $K^0(X)=S_{vv}(v^*(X),X)$.
These are exact stationary data, distinct from the finite
polynomial centering used to bound the integral.

Let $G(v,X)$ be the following single exterior polynomial.
Take the product of all hard $J(v_e)/J(0)$ and fine
$w(U_p)/w(1)$, with the densities of
[reserve (1)](overlap_full_activities_reserve_dec24.md).
Multiply by the original Berezin integral of the fine
exponent with all its independent left tags and
$$
       \exp\!\left[
           (\chi_b-b^{-1/2}Q_b\lambda)^T
            C'(\chi_b-b^{-1/2}Q_b\lambda)/(2c_b)\right].
$$
Use the actual descending $Q_b$ with all thermal signs.
Integrate the independent nonroot frames on the whole
product. The factor $c_b^{6V_b}$ already occurs in
$B_b(t)$ of regular (1). At the origin the scalar of
$G$ is positive. In fact the fine free kernel with
thermal signs is invertible and the added nonnegative
projection preserves accretivity, with the original
positive orientation. This argument only concerns the
stationary evaluation. All other configurations in the
actual integral keep their full polynomials.

Use the notation $G_*,G_*^{(l)},S_*^{(l)}$ for the
value and the indicated $l$th **hard** derivatives
at $v^*(X)$. Let $Z$ be a real centered Gaussian on the
hard space with covariance $K^0(X)^{-1}$ and use $[Z^l]$
for evaluation on $l$ copies of $Z$. Define
$$
 \begin{aligned}
 F_0(X)&=-\tfrac12\log\det K^0(X)+\log G_*,\\
 F_2(X)&=G_*^{-1}\,\mathbb E\Big[
       \tfrac12 G_*^{(2)}[Z^2]
       -\tfrac16 G_*^{(1)}[Z] S_*^{(3)}[Z^3]\\
   &\hspace{37mm}
       -\tfrac1{24}G_* S_*^{(4)}[Z^4]
       +\tfrac1{72}G_*(S_*^{(3)}[Z^3])^2\Big].
 \end{aligned}                                                       \tag{1}
$$
Only the invertible stationary polynomial occurs in (1).
For each finite torus, the coefficient expansion of
$\log\rho_b(\exp X)-B_b(t)$ at the origin in $X$ starts
with
$$
                  -t^{-2} S_*(X)+F_0(X)+t^2 F_2(X).                \tag{2}
$$
Indeed in the stationary neighborhood take
$v=v^*(X)+tZ$ with the Gaussian above. The quadratic
gives $\det K^0(X)^{-1/2}$ after the explicit constants
in $B_b(t)$ are removed. Expand the cubic, quartic
and $G$. The two odd terms have zero expectation.
The coefficient of $t^2$ before taking the logarithm
is precisely the expectation in (1). For the remainder,
use a smooth cutoff on a ball of strict positive centered
quadratic lower bound. On that ball the scaled Taylor
derivatives are bounded by a polynomial in the displacement
times a smaller Gaussian. For example use the integral
second derivative of
$S(v^*+tZ,X)-S_*(X)$ divided by $t^2$.
Derivatives in $X$ satisfy the same estimate at each
fixed order. Shrink the ball if necessary. On its complement
the action exceeds the minimum by a positive amount, by
compactness and uniqueness at the origin, for all sufficiently
small $X$ on this finite torus. Derivatives of the original
integrand there give at most fixed inverse powers of $t$
times this exponential after subtraction of the minimum.
Use the smooth extensions and vanishing original collar,
or differentiate the undivided polynomial on its support.
This proves (2) to any further finite order for fixed
torus. No uniform lower bound on the complement has been used.

## 2. A remainder uniform in the period

For a list $I$ of $l\le4$ ordinary real coordinate
derivatives in $X$, take the jet at $X=0$. With $t>0$,
$$
 \boxed{\displaystyle
 \left\|
  \partial_I\{\log\rho_b(\exp X)-B_b(t)
             +\beta S_*(X)-F_0(X)-\beta^{-1}F_2(X)\}_{X=0}
            \right\|_{\rm root}
           \le C\beta^{-2}.}                                       \tag{3}
$$
Here the bound uses the sum over free marked locations
and field and source coefficients at fixed positive
radii with one root. For a term with slots or marks use
any of them as root. A weight $e^{s D}$ is allowed with
$D$ the minimum size of a connected set containing the
external locations and $s>0$ sufficiently small.
For the scalar without marks use absolute value per site.
The statement is about the combined jets. There is no
claim that a derivative of the large-field indicator
in a single arbitrary representation cancels separately.

To prove (3), apply [regular §3](overlap_full_activities_regular_dec24.md)
through total order $2l+4$ to
$\partial_I\mathcal L_b(t,0)$ in scaled coordinates.
At each nonzero $t$ this is $t^l$ times the unscaled jet.
Taylor expand in $t$ through $l+3$. At each fixed period,
(2) identifies all Taylor coefficients through that order.
For $l=0,1$ the possible negative powers vanish because
$S_*(0)=0$ and $S_*'(0)=0$. For every $l$ the only
possible nonzero powers are $l-2,l,l+2$ by (2) and
the parity (3) of regular. The Taylor remainder is
bounded by $C|t|^{l+4}$ in the rooted sum, uniformly by
regular §3. Each support before summation spans its
external locations, so passage to the displayed external
weight costs no more. For the unmarked scalar sum use
the sum over roots divided by volume. Divide by $t^l$.
This also proves the individual uniform bounds on the
three coefficient jets in (2). A bound merely uniform
after dividing a fourth derivative by $\beta^2$ would
not give (3).

## 3. Consequences for the same unintegrated output

At zero external tags and near identity the stationary
matrix is $L_b=D_m+t_b Q_b^T Q_b$, $t_b=1/(bc_b)$.
Its inverse exists at the stationary configuration near
zero on each fixed torus. Put
$$
       A_b=c_b^{-1}(1-t_b Q_bL_b^{-1}Q_b^T).
$$
Then the field-dependent term of $\log G_*$ is exactly
$\chi_b^TC'A_b\chi_b/2$. For the quartic of $F_2$
the formula is especially simple. Write
$q(v,X)=\chi_b^T C' A_b(v,X)\chi_b/2$ using the same
construction at nearby hard links. Then
$$
                 [F_2]_4=\tfrac12\mathbb E
                          \big[(\partial_v q)_*[Z]\big]^2,          \tag{4}
$$
where the expectation is of the **square**. This is
because only the two derivatives on the exponential of
$q$ can produce two quadratic factors after dividing
by $G_*$. In particular (3) bounds the unrestricted
quartic by $C/\beta$ and the **sum of all higher**
source-free field degrees at least six by $C/\beta^2$
at the stated radii, including their first four unscaled
flat gauge derivatives. There is no assertion of
Gaussianity of the marginal. For noninvariant source
terms even $\log G_*$ need not be quadratic, since
the Haar integrals in its definition precede that logarithm.

The untagged scalar stiffness at identity is
$\beta S_*''(0)$ for the negative logarithm up to a
rooted error bounded by $C$. Direct hard minimization
gives precisely $P_{\rm f}$ of
[stiffness (1)](overlap_neutral_decay_stiffness_dec24.md),
blob **6174f482d45e603c33a45d15b46d32ee6e443dd3**.
In particular the nonscalar momentum dependence of
that calculation persists. The row estimate here is at
the identity array after **actual** compact integration.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
