# Opening with the inverse restricted on both sides of an array

Paper result for [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
Renko6626 and OpenAI Codex (subagent /root/gf2). We prove a weighted
bound for the actual first and second deleted products. For a
specified array, including certain field-selected arrays, this
removes the global count of competing bands. It replaces the two
one-sided hard norms by quantities involving the hard inverse
**between** the observed regions. No next gap, pressure comparison
or independence of the marks enters the estimate.

For example, take a fixed set $I$ of $n$ link marks on a compact
interior collar. In the notation below write $X$ for the inverse
of the hard block, extended by zero, $K_e$ for the exponential
weight about a mark and $W^2=\sum_{e\in I}K_e^2$. Let $d_e$ be the
norm of the first compressed response. Then for $j=1,2$,
$$
 \boxed{\displaystyle
 \int_{\mathcal D_{I}} H_j
 \left(
 \frac{(\sum_{e\in I}d_e)^2}
 {1+n(1+\sqrt\beta)+\sum_{e\in I}\|K_e X K_e\|+
                             \|W X W\|_{\rm HS}}
 \right)^j d\mu_0\le C z_0 .}                                      \tag{M1}
$$
Here $\mathcal D_I$ is the domain below with all marks in $I$
allowed. In particular, if the numerator is bounded below and the
denominator is $O(1/w)$, the two scalar budgets hold on that
part of the gauge law even if the number of other localized
singular lines near $w$ diverges. We do not prove that these
conditions hold on most fields.

## 1. Sources and normalization

Use main `2132234d97c878a75827fbc268fe8642d228f42d`,
[regulator](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md)
19–65, [D11 anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md)
3–52 and [sources](../../overlap_d11_nonexact_center_flux_20261226/sources.md)
176–207. Local suppliers in the same research family are

* Q, `first_quartet_integral`,
  `4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf`,
  local.md (L1)–(L2),(L4) and averages.md (A1), lines 63–83,
  115–145. These supply the projection model, locality, Haar
  maximal inequality and the polynomial interval method.
* O, `actual_higher_saturation_budget/Opening.md`,
  `16d3c3388c4ee82517a573a7b65eded3f7df2d18`,
  §§1–5, in particular (O6)–(O11) for the earlier criterion.
* C, `actual_opening_complement_coverage`,
  `cc1a98cb0bf3acd4e94a3350f78aa874ed9bbe9c`,
  Coercivity.md (C1)–(C8), Payment.md (P2),(P9).

Use equal even sides $N$, $V=N^4$, all four AP fermion seams,
periodic fundamental $SU(2)$ links, the adjoint shifts and
$B=0$. The original density $g_0=\prod_f W_\beta(U_f)$ includes
the entire smooth collar, $d\mu_0=g_0\,dU$ for probability Haar,
$\beta\ge0$. Write $P=(1+\operatorname{sign}H_W)/2$ for the
positive projection of the mass-one Hermitian Wilson matrix and
$Q_+=(1+\Gamma)/2$. Use
$$
 D=Q_+P+(1-Q_+)(1-P),\qquad C_{\rm spin}=\mathrm{spinJ}^{-1}\Gamma .
$$
With the positive exponent and $\operatorname{Pf}C_{\rm spin}=1$,
$c_0=\operatorname{Pf}(C_{\rm spin}D)$ is the **one** massless
Majorana vacuum and $z_0=\int c_0\,d\mu_0$. Order the heights of
$D$ once per skew pair and set $H_j=\prod_{i>j}\sigma_i$.
The test below is scalar. The original left-source signs, mixed
minors on the same links and undivided saturation in D11 are
unchanged. There is no source identity replacing them by a
positive scalar.

Work on $\mathcal D=\{g_0 H_2>0,\ \nu=0,\ s=\sigma_2<1/2\}$
where $\nu=\operatorname{Tr}\Gamma(1-D)$. In Q (L1) the map
$F=Q_+|_{\operatorname{ran}P}$ into $\operatorname{ran}Q_+$ is
**square**. Use one selected right quaternionic line $S$ and
its left line $T$ at the smallest height, writing the same letters
for paired isometries from $\mathbb C^2$. Use measurable selections
also at ties. Write $F=\operatorname{diag}(Y,G)$ in these splittings.
The invertible $G$ acts between the orthogonal hard complements,
and $X=G^{-1}$ is extended by zero on all other slots. Then
$$
 \|Y\|=s,\qquad |\det_{\mathbb C}G|=H_2,\qquad
 c_0=|\det_{\mathbb C}F|=s^2H_2,\qquad H_1=s H_2 .                  \tag{M2}
$$
In particular a zero quartet at $s=0$ is allowed. No inverse of
$F$ at a singular starter is needed. Events with $H_2=0$ give no
contribution to either deletion. Extra index components with
$H_2>0$ outside $\mathcal D$ are not paid by this argument.

## 2. Arrays and the stronger bound

Use Q's mark $e$ (one positive link, one of three fixed unit Lie
axes) and $K_e=\exp[-\kappa\operatorname{dist}(\cdot,e)]$ as a
site multiplier. Fix $\kappa>0$ sufficiently small that Q (L4)
also holds at **twice** the exponent. Use complex Hilbert–Schmidt
norms, operator norms unless indicated and trace norm $\|\cdot\|_1$.
Set
$$
 a_e=\|K_e S\|_{\rm HS},\quad b_e=\|K_e T\|_{\rm HS},\quad
 \alpha_e=a_e b_e,\qquad d_e=\|T^\dagger\dot F_0 S\| .
$$
Here $F_t$ uses Q's unitary parallel transport to the starter
spaces on the right-translation orbit $\Phi_{e,t}$. By (L4),
$d_e\le C\alpha_e$ and $\sum_e(a_e^2+b_e^2)\le C$. Each
$\alpha_e>0$ on a finite lattice.

Take fixed Borel array rules with weights
$0\le l_e,u_e,\omega_e\le1$. The first two are evaluated at
the starter, the last at an endpoint. On the tested domain, for
each $e$ with $l_e>0$ require an allowed mark and, along
$|t|\le c_* / h_e$, require
$$
 l_e(U)\le C_*\omega_e(\Phi_{e,t}U),\qquad
 \omega_f(\Phi_{e,t}U)\le C_* u_f(U)\quad\text{for all } f.          \tag{M3}
$$
Here $c_*>0,C_*<\infty$ are fixed. Set $h_e=1+\sqrt\beta$
for marks on Q's fixed inner collar, with $c_*$ small. For a
variable collar add the reciprocal radius from Q/averages 65–83.
The trajectory stays positive and for one of the signs of $t$ has
$g_0(\Phi_{e,t}U)\ge c g_0(U)$. This follows by choosing the sign
of the initial log derivative and using the bound on the second
derivative on that interval. We may set $l_e=0$ for unavailable
marks. Require a measurable starter domain $\mathcal A\subseteq
\mathcal D$ on which (M3) holds. No selection after taking a
supremum over unrelated rules is allowed at zero cost.

At the starter put
$$
 \begin{aligned}
 W^2&=\sum_f u_f K_f^2,& D_I&=\sum_f u_f\delta_f,
       &\delta_f&=\|K_f X K_f\|,\\
 A_e&=\|W X K_e\|_{\rm HS},&
 B_e&=\|K_e X W\|_{\rm HS},&
 r_e&=h_e+\delta_e+a_e A_e+b_e B_e,\\
 R_I&=1+D_I+\sum_{e:l_e>0} l_e r_e.
 \end{aligned}                                                       \tag{M4}
$$
Thus $W$ is a nonnegative site multiplier, uniformly bounded.
$D_I$ here denotes a sum of local inverse norms. O uses a separate
competitor count. For any fixed integer $p\ge1$ put
$$
 J_p=\sum_e l_e\alpha_e (d_e/\alpha_e)^{(p+1)/(2p)} .
$$
We prove
$$
 \boxed{\displaystyle\int_{\mathcal A} H_j
          \left(\frac{J_p^2}{R_I}\right)^j d\mu_0\le C_p z_0 ,
                  \qquad j=1,2 .}                                 \tag{M5}
$$
Constants may depend on (M3) and the fixed collar convention.
For $l=u=\omega=\mathbf1_I$, (M3) is automatic. Moreover
at $t=0$ in (M3), $l_e\le C_*^2 u_e$, so in general
$$
 R_I\le C\left(1+\sum_{l_e>0}l_e h_e+D_I+\|W X W\|_{\rm HS}\right). \tag{M6}
$$
Indeed $\sum_e u_e A_e^2=\sum_e u_e B_e^2=\|W X W\|_{\rm HS}^2$
by cyclicity and the definition of $W^2$. Apply Cauchy–Schwarz
with the bounded sums of $a_e^2,b_e^2$. This proves (M1) from
(M5) with $p=1$.

## 3. The one-link calculation

Fix a tested mark and suppress its subscript, putting $K=K_e$.
In the initial frame Q (L4) and its fixed-order derivative
argument in Q/averages 85–103 give
$$
 F_t-F=K L(t)K,\qquad
 \|L(t)\|_1\le C |t|,\qquad
 \|L^{(i)}(t)\|_1\le C_p\quad(1\le i\le p+1).
$$
Indeed first use $K^2$ on each side of the differentiated map.
Strip one $K$ at either end and use $\|K\|_{\rm HS}\le C$ for
the two remaining factors. All rectangular maps are extended by
zero in their specified domain and codomain. Set
$$
 M(t)=(1+L(t) K X K)^{-1}L(t).
$$
Whenever $|t|r_e$ is small, the inverse here is bounded by two.
Matrix multiplication and the determinant identity
$\det(1+AB)=\det(1+BA)$ give
$$
 \begin{aligned}
 \det G_t/\det G&=\det(1+L K X K),\qquad
 X_t=G_t^{-1}=X-X K M K X,\\
 Y_t&=Y+T^\dagger K M K S,\\
 S_t&=S-X K M K S,\qquad
 T_t=T-X^\dagger K M^\dagger K T.                                   \tag{M7}
 \end{aligned}
$$
Here $G_t$ is the hard compression of $F_t$, $Y_t$ the Schur
complement and $S_t,T_t$ the right and left graph maps without
normalizing them. To see the identities, the hard compression of
$K L K$ has projections on both ends that are absorbed by $X$.
The inverse follows by multiplication, and
$L-L K X_t K L=M$ gives the soft and graph identities.
In particular $|\det G_t|\ge c H_2$ by the trace-log series,
since $\|L K X K\|_1\le C|t|\delta_e$. When $Y_t$ is invertible,
$$
                   F_t^{-1}=X_t+S_t Y_t^{-1}T_t^\dagger .           \tag{M8}
$$
The derivative of $M$ of order $i\ge1$ costs
$C_p(1+\delta_e)^{i-1}$ through order $p+1$. For instance expand
$M=\sum_{n\ge0}(-L K X K)^n L$. A differentiated term with $b$
differentiated $L$ factors has $b\le i$, and its remaining
$n+1-b$ factors contribute powers of $C|t|$. Keep $b-1$ powers
of $\delta_e$ and sum a convergent geometric series in
$C|t|\delta_e$ with polynomial factors in $n$. Consequently the
Taylor coefficients $Y_i^{\rm jet}$ of $Y_t$ at zero satisfy
$$
 \|Y_i^{\rm jet}\|\le C_p\alpha_e r_e^{i-1},\qquad
 \left\|Y_t-Y-\sum_{i=1}^p t^i Y_i^{\rm jet}\right\|
       \le C_p \alpha_e r_e^p |t|^{p+1}.                           \tag{M9}
$$
The first coefficient has norm $d_e$. This proof does not commute
$K$ past a spectral projection or estimate the unweighted graph
norms by a constant.

Use the following amplitude from Q (A3) with the new radius cost.
$$
 q_e=c_p\max_{1\le i\le p}
 \left(\frac{\|Y_i^{\rm jet}\|^{p+1}}{(\alpha_e r_e^p)^i}
          \right)^{1/(p+1-i)} .                                    \tag{M10}
$$
Set it to zero off the tested marks. By (M9),
$q_e\le C_p c_p\alpha_e/r_e$. For $q=q_e>0$, $s\le q$, use
$T_0=\min_{i:Y_i^{\rm jet}\ne0}(q/\|Y_i^{\rm jet}\|)^{1/i}$
with $1\le i\le p$. On the favorable side of $[T_0/2,T_0]$
there is a fixed positive fraction of times at which
$$
  c'_p q\le\|Y_t\|\le C'_p q,\qquad
  |t|r_e\le\varepsilon_p,\qquad
  q\le C_p |t|\alpha_e .                                            \tag{M11}
$$
For clarity, the maximizing index in (M10) and (M9) give
$T_0 r_e\le C_p c_p^{1/i}$ and
$\alpha_e r_e^p T_0^{p+1}\le c_p^{(p+1-i)/i}q$.
The minimizing index gives $q\le C_p T_0\alpha_e$.
After scaling time by $T_0$, all polynomial coefficients have
norm at most $q$ and at least one nonconstant coefficient has
norm $q$. The monomial Gram matrix on either signed half-interval
is positive definite. In the fixed two-by-two matrix space this
gives a lower bound $c'_p q^2$ on the mean squared norm as well
as a uniform upper bound $C'_p q^2$. Take $c_p$ sufficiently
small to absorb the remainder and make $\varepsilon_p$ as small
as needed below and in (M3). This proves (M11) as in Q. In
particular $c_0(\Phi_{e,t}U)=|\det G_t|\,\|Y_t\|^2\ge c H_2 q^2$
there, by quaternionic pairing.

## 4. A single endpoint allocation for all marks and scales

On a positive endpoint of index zero where the actual endpoint
restriction $F_{\rm end}$ is invertible, use
$$
 Z_f=\|K_f F_{\rm end}^{-1}K_f\|,\qquad
 b'_e=\frac{\omega_e Z_e}{\sum_f\omega_f Z_f} .                     \tag{M12}
$$
The inverse is extended by zero in the ambient space. Set these
weights to zero in all other cases, including zero denominator.
These are Borel functions of the endpoint alone and
$\sum_e b'_e\le1$. No inverse at a vacuum zero occurs.

Along the orbit in (M11), $F_{\rm end}^{-1}=V(t)F_t^{-1}$,
where $V(t)$ is the Wilson parallel transport. Uniformly in $f$,
$$
 Z_f\asymp\|K_f F_t^{-1}K_f\| .
$$
Indeed $[\dot P,P]=K_e L_* K_e$ with $\|L_*\|\le C$ by Q's
resolvent locality. By the triangle inequality for distance
to the two ends of a link,
$\|K_f K_e\|\,\|K_e K_f^{-1}\|\le e^\kappa$.
Thus the conjugated transport equation has bounded generator
and both $K_f V(t)^{\pm1}K_f^{-1}$ are uniformly bounded.
This step keeps the endpoint frame change even at distant marks.

At the active mark (M7) gives
$$
 \|K S_t\|_{\rm HS}\ge (1-C|t|\delta_e)a_e,\qquad
 \|K T_t\|_{\rm HS}\ge (1-C|t|\delta_e)b_e,\qquad
 \|K X_t K\|\le C\delta_e .
$$
Each of $K S_t,K T_t,Y_t$ has two equal singular values by
the quaternionic symmetry, preserved by the real site weights.
Therefore
$$
 \|K S_t Y_t^{-1} T_t^\dagger K\|
 =\frac{\|K S_t\|_{\rm HS}\|K T_t\|_{\rm HS}}{2\|Y_t\|}
 \ \ge c\,\alpha_e/q .
$$
Since $q\delta_e\le C_p c_p\alpha_e$, (M8) gives
$Z_e\ge c\alpha_e/q$ by making $c_p$ small. In this absorption
the constants in the bounds on $\|Y_t\|/q$ are independent of
how much further we shrink $c_p$.

For the sum over the array (M7) instead gives
$$
 \begin{aligned}
 \sum_f u_f\|K_f X_t K_f\|&\le D_I+C|t| A_e B_e,\\
 \|W S_t\|_{\rm HS}&\le C+C|t|a_e A_e\le C',\\
 \|W T_t\|_{\rm HS}&\le C+C|t|b_e B_e\le C'.
 \end{aligned}
$$
For the first line apply Cauchy–Schwarz to
$\|K_f X K\|_{\rm HS}\|K X K_f\|_{\rm HS}$ with weights $u_f$.
In particular
$q|t| A_e B_e\le C(|t|a_e A_e)(|t|b_e B_e)\le C$
by (M11). The sum of the graph terms is bounded by
$\|W S_t\|_{\rm HS}\|W T_t\|_{\rm HS}/\|Y_t\|\le C/q$
by the same weighted inequality. Combining (M3),(M8),(M12),
$$
              b'_e(\Phi_{e,t}U)\ge
               \frac{c\,l_e\alpha_e}{1+q_e D_I}.                    \tag{M13}
$$
Large **unweighted** graph norms away from the array are harmless
here. This is the reason for using an endpoint inverse and for
controlling both legs of the hard update.

Apply Q (A1) to $f_e=(b'_e c_0 g_0)^{1/2}$.
The integral against Haar of the sum of squares of the two-sign
one-sided maximal averages is at most $8 z_0$ (taking the larger
average at each mark). On $s\le q_e$, $q_e>0$, average to length
$T_0$ on the chosen side. By (M11),(M13) and the favorable density
bound, a fixed fraction has $f_e^2$ at least
$c g_0 H_2 l_e\alpha_e q_e^2/(1+q_e D_I)$. On $s>q_e$ use
$H_2 q_e^2\le c_0$ and $\sum\alpha_e\le C$. This proves
$$
 \boxed{\displaystyle
 \int_{\mathcal A} H_2\sum_e
     \frac{l_e\alpha_e q_e^2}{1+q_e D_I}\,d\mu_0\le C_p z_0 .}       \tag{M14}
$$
In particular the choice of order in (M10) need not succeed at
first order to use (M14).

Set $x=\sum_e l_e\alpha_e q_e$. By Cauchy–Schwarz the sum
inside (M14) is at least $x^2/(C+D_I x)$. The first jet in
(M10) gives $q_e\ge c_p\alpha_e(d_e/\alpha_e)^{(p+1)/p}/r_e$
on the tested marks. Thus $J_p^2\le C_p R_I x$ by another
Cauchy–Schwarz. Since $x^2/(C+D_I x)$ is increasing on $x\ge0$,
$D_I\le R_I$ and $J_p\le C_p$, the integrand pays
$c H_2 J_p^4/R_I^2$. This proves (M5) at $j=2$.
The case $j=1$ follows by integrated Cauchy–Schwarz from
$H_1^2=H_2 c_0$, including $s=0$.

## 5. How to apply the test

There is a version with only nonnegative spectral data. Write
$X=\sum_i \rho_i^{-1}v_i z_i^\dagger$ on hard complex singular
vectors, with both members of each pair retained. Then
$$
 D_I,\ \|W X W\|_{\rm HS}\ \le\ \|W X W\|_1
 \ \le\ \sum_i \rho_i^{-1}\|W v_i\|\|W z_i\|.                      \tag{M15}
$$
Indeed if $W\ne0$ it is invertible since each $K_f$ is.
The multipliers $L_f=\sqrt{u_f}K_f W^{-1}$ use the
array weights of (M4) and satisfy $\sum_f L_f^2=1$.
Apply the singular expansion of $W X W$ and Cauchy–Schwarz
to $\sum_f\|L_f(W X W)L_f\|$ for the first bound.
The zero array is immediate. For comparison with O use the **wide**
starting band $[\tau/(2L),2L\tau]$ for the endpoint band
$[\tau/L,L\tau]$. Its contribution to the last sum is bounded by
$$
 \frac{2L}{\tau}
 \sqrt{\operatorname{Tr}(W^2 P^g_\tau)
       \operatorname{Tr}(W^2 P^{g,\mathrm{left}}_\tau)} ,
$$
with O's right and left hard projections. Include every other
scale including the units and all lower lines. For multiple bands
one can partition the positive heights into disjoint subsets
of the wide bands and the remainder before bounding. No estimate
here substitutes a narrow starting count for the wide one.
(M12) itself uses the complete spectrum and needs no dyadic grid.

Thus C/Payment (P9) may additionally remove any measurable region of
$\mathcal A$ where $J_p^2\ge c w R_I$, for either $j=1,2$.
Indeed its integral of $w^j H_j$ is at most $C_p c^{-j} z_0$.
The same holds if the average of $(J_p^2/(w R_I))^j$ with
weight $H_j$ on that region is bounded below by $c^j$,
formulated by cross multiplication. This works for any $w>0$,
including $a$ and $a(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$
on the fixed-side fit in C/Rough.md lines 12–23. For a fixed array
of complete site marks one can use C's (C2) or (C6) lower bounds
on the summed responses since $\sum_{\mu,a}d_{x\mu a}\ge d(x)$.
A simple sufficient regime at $p=1$ is
$\sum_{e\in I}d_e\ge c$, $n(1+\sqrt\beta)\le C/w$ and
the sum in (M15) at most $C/w$. There is no further hypothesis
on the number of occupied annuli or on hard lines elsewhere.
This does not relax O's cap when applying O outside this test.

A selector depending on the exterior of a deterministic candidate
array satisfies (M3) with equal weights supported inside the
array. Another example uses a score per mark uniformly Lipschitz
in any one translated link, say constant $B_*$. Use a threshold
$A$ for $\omega_f$ (score at most $A$), threshold
$A-B_*c_* /(1+\sqrt\beta)$ for $l_f$ and threshold
$A+B_*c_* /(1+\sqrt\beta)$ for $u_f$. The triangle inequality
proves (M3). For example a maximum of neighboring face chord
lengths has such a Lipschitz bound. Arbitrarily centering a
small set on a singular vector after observing the links has
no such automatic guarantee.

To see strict scale separation at the matrix level take a paired
diagonal singular model with a soft line of height $w^4$ at an
observed site and unit derivative there. One hard line of height
$w^3$ has amplitude $w$ at another coordinate of that site,
with the rest at distance giving $K_e\le w^3$. Take identical
left and right lines. Other remote mutually orthogonal lines of
height $w$ can be added, each on separate coordinates there.
Complete the hard space at height one. For the single mark the
one-sided cost is at least $w^{-2}$, whereas compressing both
sides costs $O(w^{-1})$ by the squared mass of the $w^3$ line,
the remote projection bound and $\|K_e\|_{\rm HS}\le C$.
This separates the radius tests when $1+\sqrt\beta=O(1/w)$.
It is an algebraic comparison only. Existence and frequency
of such gauge fields do not follow. Delocalization, weak response,
large restricted inverses, unstable selectors and nonminimal index
remain possible obstructions to full coverage.

Run `python3 -I -B mass_checks.py` for finite exact checks of the update,
allocation algebra and the separation example. These checks do
not establish any measure or uniform locality estimate.
