# Summing the contact remainders through every current degree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C18 and E13.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [jets (1)–(4)](overlap_current_split_jets_dec24.md)
through **8be1d37ca6b4a9c93125631fa8cf368b31c57603**.
Keep every original period with the fixed physical lift,
both chiralities, $0\le m\le1$ and any deterministic lists
of the stated tags. Give the current profiles unit $C^{40}$
norm, the other tags their previous unit balls. Use left
sources with a nonnegative radius $r_i$ on each tag, the
sum at most $R$ in each of the three lists of equations,
ordinary tags and currents. The numbers in the lists can
be arbitrarily large. For an exterior polynomial $Y$ use
$$
      \|Y\|_{r,p}
       =\sum_{S\ {\rm ordered\ subsets}}
          \left(\prod_{i\in S\ {\rm tags}} r_i\right)
                            \|Y_S\|_{L^p(\mathbb P_m)} .
$$
We allow variation on a singular list for any coefficient
by using its variation mass in place of its absolute value.
In products concatenate the lists with the original
multiplicities as in [joint series §1](overlap_joint_series_dec24.md).
Then $\|YZ\|_{r,p}\le\|Y\|_{r,2p}\|Z\|_{r,2p}$ by
submultiplicativity and Hölder before summation.

For the quadratic $E=Q(K)-J(P)$, with the first multiplier
of [filter (2)](overlap_current_split_filter_dec24.md) and
the two Taylor orders specified in jets §1, every fixed
$1\le p<\infty$ and finite $R$ satisfy
$$
   \boxed{\displaystyle
       \|\exp(\pm E)-1\|_{r,p}\le C_{p,R}\ell^C\beta^{-1/3}.}       \tag{1}
$$
The inverse sign is included. The estimate on terms of
degree at least $n$ gains $2^{-n}$ with $2R$ on the
right. This is an estimate on the exterior factor evaluated
under the full probability. Its use on the original
undivided coefficients requires the distinction in §3.

## 1. A single event for the entire profile ball

Fix a compact enlargement of the current support inside
the lift. The proof of [projection (2)](overlap_current_flow_projection_dec24.md)
and [tiles (3)–(5)](overlap_current_flow_tiles_dec24.md) supplies
a common event $\mathcal G$ with
$$
 \begin{aligned}
 \mathbb P_m(\mathcal G^c)&\le C e^{-c\beta},\\
 \|\Pi_{\beta^{-1/2}}v(f)\|_2&\le C\ell^C\beta^{-1}\|f\|_{C^8}
               \quad\text{on }\mathcal G
 \end{aligned}                                                       \tag{2}
$$
simultaneously for all current columns on that enlargement.
To see this, take the Fourier modes on a larger fixed
coordinate box, multiplied by a fixed cutoff equal to
one on the enlargement and again supported in a lift
with margin. Use all component and plane choices and
frequencies $|k|\le\beta^2$, dividing each test by
$C(1+|k|)$ for the first derivative bound. This list
is polynomial in $\beta$. The failure probability in
tiles (4) for a polynomial family is at most
$C\beta^C(1+\log n_0)n_0^{-1/3}\le C'e^{-c\beta}$
with $n_0$ the side of the physical tile, since $a n_0$
is fixed. The constants were chosen for the whole list.
The sum of the coefficients times $C(1+|k|)$ is bounded
by $C\|f\|_{C^8}$ by integration by parts. For larger
frequencies bound the profile tail in supremum norm by
$C\beta^{-8}\|f\|_{C^8}$ and use the deterministic
$C\sqrt\beta$ column bound on unit supremum profiles.
This proves (2), without a union over all tags.

In jets §3 the differentiated test supplies
$C(1+|k|)^4|\widehat f(k)|$. The two remaining phase
profiles, including cutoffs and the second test,
cost at most $C(1+|k|)^{16}$ in the product of $C^8$
norms. The current $C^{40}$ ball is therefore sufficient
for absolute summation. Thus on $\mathcal G$ **every**
entry is bounded by $C\ell^C\beta^{-1/3}$, including the
mixed entries by their deterministic bound. The total
weighted sum of absolute coefficients of $E$ is then at
most $C R^2\ell^C\beta^{-1/3}$. The same bound holds
using the supremum on $\mathcal G$ before summation.
Exponentiation gives (1) on this event.

## 2. The cost of the complementary event

A direct exponential of the worst entry $\beta^{8/3}$
in jets (2) would exceed the probability gain in (2).
Use a finite-dimensional part in the **current arguments**
only. Expand each current profile on a fixed larger
coordinate box as in §1 and retain frequencies through
$D=\lceil\beta^{1/8}\rceil$, multiplying by a fixed smooth
cutoff equal to one on the common support. Choose the
enlargements from §1 with the margins needed for these
new profiles. The discarded part, after this cutoff,
has $C^{12}$ norm at most
$$
        C\sum_{\substack{|k|>D\\{\rm Fourier\ modes}}}
                          (1+|k|)^{-40+12}
                     \le C' D^{-24}\le C'\beta^{-3}.
$$
The retained $C^{12}$ norms are bounded. In the
current–current entries put the bilinear evaluation on
the two retained parts into $E_1$, with zero in all
other entries. Write $E=E_1+E_2$. The deterministic
estimates of jets (2) give
$$
        |(E_1)_{ij}|\le C\beta^{8/3},\qquad
        |(E_2)_{ij}|\le C\beta^{-1/3} .
$$
Indeed the other current–current terms have at least
one discarded profile, and $a^{2/5}\beta^2$ is smaller
than $\beta^{-1/3}$ eventually.

The skew matrix $E_1$ factors through the same deterministic
profile space of dimension at most $C D^4$, including
the fixed number of spin and current components. Hence
$E_1^l=0$ in the exterior algebra for $2l>C D^4$.
The ordered product signs do not affect the following
absolute bounds. Using entry suprema on all fields,
$$
 \begin{aligned}
 \|\exp(\pm E)\|_{r,\infty}
 &\le e^{C R^2\beta^{-1/3}}
    \sum_{\substack{0\le 2l\le C D^4\\{\rm powers}}}
                      \frac{(C R^2\beta^{8/3})^l}{l!}
     \le \exp(C_R\sqrt\beta\,\ell).
 \end{aligned}                                                       \tag{3}
$$
Here $\|\cdot\|_{r,\infty}$ may even take the supremum
over the closed gauge support separately in each
coefficient. The two quadratics commute and the truncated
series is a polynomial identity on each field.
Multiplication by the indicator of $\mathcal G^c$ now
costs at most $C e^{-c\beta/p}$ in each $L^p$ estimate.
This proves (1) on adding the two pieces. Doubling all
radii proves the tail assertion.

## 3. Exact factor and direction of the comparison

At fixed links and before gauge integration let
$\mathcal Z_{\rm ext}=\exp(-J(P))\mathcal Z$ with
$\mathcal Z$ and $\mathcal Z_{\rm low}$ of filter §3.
Thus, coefficientwise on every field,
$$
           \mathcal Z_{\rm ext}=e^E\mathcal Z_{\rm low},
       \qquad \mathcal Z_{\rm low}=e^{-E}\mathcal Z_{\rm ext}.      \tag{4}
$$
For $m>0$ divide by $p_m$. For any further common
exterior multiplier $Y$ write $X_{\rm low}=Y\mathcal Z_{\rm low}/p_m$
and likewise $X_{\rm ext}$. We obtain
$$
 \boxed{\displaystyle
 \|X_{\rm ext}-X_{\rm low}\|_{r,p}\le
 C_{p,R}\ell^C\beta^{-1/3}
       \min\big(\|X_{\rm ext}\|_{r,2p},\|X_{\rm low}\|_{r,2p}\big).} \tag{5}
$$
A bound in all fixed finite moments on one side thus gives
the same property on the other and a vanishing difference.
This includes joint observation by bounded functions of
the fine gauge links and subsequent gauge projections by
variation contraction. The first and second derivative tests
of mass and gauge parameters are not asserted here.

At mass zero (4) remains exact. On the set $p_0=0$
the $L^p(\mathbb P_0)$ inequality cannot be used on a
ratio. There (3) is available before division, and one
must retain the terms of the original undivided polynomial
on that set and estimate them in $Z_0$ units. No claim
of a bounded integral of such terms follows from (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
