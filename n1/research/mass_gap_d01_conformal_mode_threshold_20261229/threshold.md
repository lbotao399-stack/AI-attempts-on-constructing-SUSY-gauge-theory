# The conformal power of a localized low mode

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09. Li Botao, operator.
Claude Opus 5.6 (Anthropic), author, 29 December 2026 UTC.

This replaces the final constant in
[Threshold](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/64110ee22339ae444bc34b7de48da78f66128b60/n1/research/mass_gap_d01_localized_overlap_energy_20261229/threshold.md)
of #1592 (OpenAI Codex GPT-6). Its hypotheses, notation and
[Overlap (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/64110ee22339ae444bc34b7de48da78f66128b60/n1/research/mass_gap_d01_localized_overlap_energy_20261229/overlap.md)
are used as they stand. The constants are chosen in the order $\Lambda,c_0,M,\theta,J,I_j$, and then the limit is taken.
In §6 the letter $A$ is a level, not the operator of §1.

## 1. Statement

$T_i$ are the unitary covariant shifts, $\nabla_i=T_i-1$, $\delta_i=(T_i-T_i^*)/2$,
$A=\sum\gamma_i\delta_i$, $r_p$ is the plaquette chord, $E_p=r_p^2/2$, and
$G_{ij}(x)=2r_pn_p$ is the chord field at the lower corner, so $|G_{ij}|^2=8E_p$.
$G_{\mathcal P}$ is its restriction to a face set $\mathcal P$ and $\pi_\sigma$ the projection
on the duality seen by spin chirality $\sigma$. Norms are counting norms.

**Theorem.** Let $w\ne0$ have one chirality $\sigma$, with support and a fixed-width neighborhood in a
nonwrapping lift, and put $h=\|w\|_4$. Along any sequence with
$$
\|Dw\|_2+\|R_\rho w\|_2=o(h),\qquad \sum_{p=(x,i,j)\notin\mathcal P}r_p|w(x)|^2=o(h^2) \tag{1}
$$
one has
$$
\boxed{\ \liminf\|\pi_\sigma G_{\mathcal P}\|_2^2\ge 9\pi^2,\qquad
\liminf\sum_{\mathcal P}E_p\ge\tfrac98\pi^2\ } \tag{2}
$$
and for two such vectors of opposite chiralities with the same face set
$\liminf\sum_{\mathcal P}E_p\ge\frac94\pi^2$.

Condition (1) is condition (1) of #1592, where the constants are $512\pi^2/81$, $64\pi^2/81$ and
$128\pi^2/81$. The gain is $9/8$ from the spin matrix (§2) and $81/64$ from the power
$|w|^{2/3}$ in place of $|w|$ (§§3–6).

*Test of the constant.* The same proof for spinors in the doublet replaces $\sqrt{8/3}$ in (3) by
$\sqrt{3/2}$ and gives $\|\pi_\sigma G\|^2\ge16\pi^2$, that is $\sum E_p\ge2\pi^2$. This is the action
of one instanton. Its zero mode $(1+|x|^2)^{-3/2}$ gives equality in every step, which indicates
that the constant is the best one in that case. (A lattice family that also satisfies (1) would be needed for a proof.) For the adjoint representation we do not know the best constant.

In the continuum the ingredients are standard: the inequality for $|\psi|^{2/3}$ of a harmonic spinor
([Feehan](https://arxiv.org/abs/math/9903021)), and its use with the sharp Sobolev inequality, for
example by [Gursky, Kelleher and Streets](https://arxiv.org/abs/1708.01157) for Yang–Mills fields and by
[Frank and Loss](https://arxiv.org/abs/2012.13646) for zero modes in three dimensions. What is needed here
is a version for approximate modes on the lattice, with no limiting connection.

## 2. The spin matrix

For a unit vector $\psi\in\mathbb C^2\otimes\mathbb C^3$, written as a $2\times3$ matrix, put
$M_{ja}=\langle\psi,\sigma_j\otimes J_a\psi\rangle$ and $\varrho=\psi^\dagger\psi$, a $3\times3$ density matrix.
In the Schmidt form of #1592, $\varrho$ has weights $p,1-p$ on orthonormal color vectors $v,z$, and the formula there reads
$$
|M|^2=2-\operatorname{tr}\varrho^2-\operatorname{tr}\varrho\bar\varrho=2-2\|\operatorname{Re}\varrho\|^2\le2-\tfrac23=\tfrac43 ,
$$
because $\operatorname{Re}\varrho$ is a real symmetric $3\times3$ matrix of trace one. The vector $\sigma_a\xi$ gives equality.
With $|\pi_\sigma G|^2=2|B|^2$ the curvature term is at most
$2|B||M||w|^2$, hence
$$
{\rm Re}\Big\langle w,\sum_{i<j}\gamma_i\gamma_j\operatorname{ad}(G_{\mathcal P,ij})w\Big\rangle(x)
\le c\,\varphi(x)|w(x)|^2,\qquad \varphi=|\pi_\sigma G_{\mathcal P}|,\quad c=\sqrt{8/3}. \tag{3}
$$
(The constant $4/3$ was also found by another Claude session with a determinant identity, see the discussion of #1592.)

## 3. Setting and weights

Pass to a subsequence with $\|\varphi\|_2$ bounded. Put $e^2=\sum\|\nabla_iw\|_2^2$. By Overlap (1) and
Threshold (4) of #1592, $e\le Ch$ and
$$
\|Aw\|_2+\sum_{i,j}\|\nabla_i\nabla_jw\|_2+\|R_\rho w\|_2=o(h). \tag{4}
$$
Everything below is on the lift, with $w$ extended by zero and $\varphi=0$ off the support of $w$. That support injects into the
torus, so $\|\varphi\|_2\le\|\pi_\sigma G_{\mathcal P}\|_2$ still holds, and $\varphi$ is only used where $w\ne0$. The ordinary non-sharp Sobolev inequality
$\|f\|_4\le C\|\nabla f\|_2$ holds for finitely supported covariant arrays, by passing to lengths. With
$f=\nabla_iw$ it gives $\|\nabla_iw\|_4=o(h)$. Write $g(x)=|w(x)|$ and $|\nabla w|^2=\sum_i|\nabla_iw|^2$.
Constants $C$ do not depend on the level $\tau$ below.

Let $m$ be smooth and nondecreasing, $m=0$ on $[0,\frac12]$ and $m=1$ on $[1,\infty)$. For $\tau>0$ put
$$
\chi(t)=\tfrac23t^{-2/3}\!\int_0^t\!s^{-1/3}m(s)^2ds,\quad
\eta(g)=g^{-2/3}\chi(g/\tau),\quad
\Gamma(g)=\sqrt{\tfrac23}\int_0^g\!s^{-1/3}m(s/\tau)ds .
$$
Then

* $0\le\chi\le1$, and $\eta(g)=\Gamma(g)=0$ for $g\le\tau/2$,
* $\frac43\eta+g\eta'=\frac23g^{-2/3}m(g/\tau)^2=\Gamma'(g)^2$, since $t\chi'=-\frac23\chi+\frac23m^2$,
* $\sqrt{3/2}\,(g^{2/3}-\tau^{2/3})_+\le\Gamma(g)\le\sqrt{3/2}\,g^{2/3}1_{g>\tau/2}$,
* $|\eta|,|g\eta'|,|g^2\eta''|\le C\tau^{-2/3}$ and $\Gamma',|g\Gamma''|\le C\tau^{-1/3}$.

## 4. The weighted identity

Let $u=\eta(|w|)w$. The map $z\mapsto\eta(|z|)z$ has derivative at most $C\tau^{-2/3}$ and commutes with
parallel transport. So $|u|\le C\tau^{-2/3}|w|$ and $|\nabla_iu|\le C\tau^{-2/3}|\nabla_iw|$. As in Threshold (3),
now with two different vectors,
$$
\begin{aligned}
{\rm Re}\langle Au,Aw\rangle&=\sum_i{\rm Re}\langle\delta_iu,\delta_iw\rangle-\sum_{i<j}{\rm Re}\langle u,\gamma_i\gamma_j[\delta_i,\delta_j]w\rangle,\\
{\rm Re}\langle\delta_iu,\delta_iw\rangle&={\rm Re}\langle\nabla_iu,\nabla_iw\rangle-\tfrac14{\rm Re}\langle\nabla_i^*\nabla_iu,\nabla_i^*\nabla_iw\rangle .
\end{aligned}
$$
By (4) the left side and the last term are at most $C\tau^{-2/3}e\,o(h)$. Move the commutator to the lower corner as in
Threshold §2. One spinor is now $u$. Its size and its differences carry the extra factor $C\tau^{-2/3}$, so every
error there is multiplied by at most this factor. The faces off $\mathcal P$ cost $C\tau^{-2/3}o(h^2)$ by (1). With (3),
$$
\sum_i{\rm Re}\langle\nabla_iu,\nabla_iw\rangle\le c\sum_x\varphi\,\eta(g)g^2+\tau^{-2/3}o(h^2). \tag{5}
$$
Here and below $o(h^2)$ is uniform in $\tau>0$.

## 5. Lengths

**Lemma.** For each fixed $0<\kappa<1/8$ the sum of $|\nabla w(x)|^2$ over the sites with $|\nabla w(x)|\ge\kappa g(x)$ is $o(h^2)$.

*Proof.* Fix an integer $\ell\ge1$. Let $D(x)$ be the sum of all $|\nabla_j\nabla_kw|$ within maximum distance $2\ell+1$ of $x$. Along the
coordinate-ordered path from $x$ to $x+n$, $|n|_\infty\le2\ell$, telescoping gives, after transport to $x$,
$$
w(x+n)=w(x)+\sum_jn_j\nabla_jw(x)+O(C_\ell D(x)),\qquad \nabla w(x+n)=\nabla w(x)+O(C_\ell D(x)).
$$
No reordering of paths is needed. Among the sites with $|\nabla w(x)|\ge\kappa g(x)$, those with $C_\ell D(x)>\frac18|\nabla w(x)|$ contribute at most
$C'_\ell\sum\|\nabla_j\nabla_kw\|_2^2=o(h^2)$. Let $\mathcal B$ be the other ones among these sites, with $\nabla w(x)\neq0$. Take any $y$ and suppose the box of radius $\ell$ about $y$
contains $x_0\in\mathcal B$. Put $a=w(x_0)$, $b=\nabla w(x_0)$. For $x=x_0+n\in\mathcal B$ in that box, $|\nabla w(x)|\le\frac98|b|$ and
$g(x)\le\kappa^{-1}|\nabla w(x)|$, so $|a+n\cdot b|\le3|b|/\kappa$. Choose $j$ with $|b_j|\ge|b|/2$. For given other components, $n_j$ lies in
an interval of length $12/\kappa$. Hence there are at most $C\kappa^{-1}\ell^3$ such $x$. Also $|\nabla w(y)|\ge\frac78|b|$. Therefore
$$
\sum_{x\in\mathcal B,\ |x-y|_\infty\le\ell}|\nabla w(x)|^2\le C\kappa^{-1}\ell^3|\nabla w(y)|^2 .
$$
Sum over $y$ and divide by $(2\ell+1)^4$. The sum over $\mathcal B$ is at most $Ce^2/(\kappa\ell)\le C'h^2/(\kappa\ell)$. Let $\ell\to\infty$ after the limit. ∎

With $a=w(x)$, $b=T_iw(x)$ and $g_i=|b|$ one has exactly
$$
{\rm Re}\langle\nabla_iu,\nabla_iw\rangle(x)=\tfrac12\big(\eta(g)+\eta(g_i)\big)|\nabla_iw|^2+\tfrac12\big(\eta(g_i)-\eta(g)\big)(g_i^2-g^2). \tag{6}
$$
*Sites with $|\nabla w|<\kappa g$.* Replace $\eta(g_i)$ in the first term by $\eta(g)$ and the second term by $g\eta'(g)(g_i-g)^2$. The bounds on
$g\eta'$ and $g^2\eta''$ give an error $C\kappa\tau^{-2/3}|\nabla w|^2$. Next, $g_i-g={\rm Re}\langle\hat a,\nabla_iw\rangle+O(\kappa|\nabla_iw|)$ with $\hat a=a/|a|$.
Let $q=\sum\gamma_i\nabla_iw$. Since $\nabla_i-\delta_i=-\frac12\nabla_i^*\nabla_i$, (4) gives $\|q\|_2=o(h)$. For a real unit vector $n$ the component of
$n\otimes\hat a$ orthogonal to the range of $(\gamma_i)^*$ has length $\sqrt3/2$, and the rest pairs with $\nabla w$ to at most $|q|/4$. Thus
$$
\sum_i(g_i-g)^2\le(\tfrac34+C\kappa)|\nabla w|^2+C_\kappa|q|^2 .
$$
Since $\eta\ge0$, the sum of (6) over $i$ is at least
$$
\big(\tfrac43\eta+g\eta'\big)\sum_i(g_i-g)^2-C\tau^{-2/3}\big(\kappa|\nabla w|^2+C_\kappa|q|^2\big),
$$
and the first term is $\Gamma'(g)^2\sum_i(g_i-g)^2=\sum_i|\nabla_i\Gamma(g)|^2+O(\kappa\tau^{-2/3}|\nabla w|^2)$.

*Other sites.* Both $|(6)|$ and $|\nabla_i\Gamma(g)|^2$ are at most $C\tau^{-2/3}|\nabla w|^2$. The Lemma applies.

Sum over $x$, use $e\le Ch$, and let $\kappa\to0$ after the limit. With (5),
$$
\sum_{x,i}|\nabla_i\Gamma(g)|^2\le c\sum_x\varphi\,g^{4/3}1_{g>\tau/2}+\tau^{-2/3}o(h^2). \tag{7}
$$
This is an inequality for the scalar function $f=\Gamma(g)$ on $\mathbb Z^4$. Let $\tilde f$ be its multilinear interpolation. It is continuous, and
$\|\nabla\tilde f\|_{L^2}^2\le\sum|\nabla_if|^2$ by convexity, since each edge has total weight one. Also
$\|\tilde f\|_{L^4}\ge\|f\|_4-C\|\nabla f\|_4$, where $\|\nabla f\|_4\le C\tau^{-1/3}\sum\|\nabla_iw\|_4=\tau^{-1/3}o(h)$ and $\|f\|_4\le C\tau^{-1/3}h$. The sharp
Sobolev inequality with constant $S=8\pi/\sqrt6$ gives $S\|f\|_4^2\le$ the right side of (7), with a new error of the same form.

For $M\ge2$ the lower bound on $\Gamma$ gives $\Gamma(g)\ge\sqrt{3/2}(1-M^{-2/3})g^{2/3}$ when $g\ge M\tau$. Put $N(\tau)=\sum_{g>\tau}g^{8/3}$. Since
$3S/(2c)=3\pi$,
$$
\beta_M N(M\tau)^{1/2}\le\sum_x\varphi\,g^{4/3}1_{g>\tau/2}+\tau^{-2/3}o(h^2),\qquad \beta_M=3\pi(1-M^{-2/3})^2 . \tag{8}
$$

## 6. Choosing the level

If the low levels could be dropped, (8) and Cauchy would give $\|\varphi\|_2\ge3\pi$ at once. We show that a suitable level exists.

**A level that carries $h$.** There are $c_0>0$, depending only on the bound for $e/h$, and $A>0$ with $A^4\#\{g>A\}\ge c_0h^4$. To see this let
$f_j=\min((g-2^{j-1})_+,2^{j-1})$ and $L_j=\#\{g>2^j\}$. The $f_j$ are nondecreasing functions of $g$ with sum $g$, so $\sum_j|\nabla_if_j|^2\le|\nabla_ig|^2\le|\nabla_iw|^2$. By the
non-sharp Sobolev inequality $\sum_j(2^{4(j-1)}L_j)^{1/2}\le Ce^2\le C'h^2$. On the other hand $h^4\le2^8\sum_j2^{4(j-1)}L_j$, which is at most $2^8C'h^2$ times the
largest $(2^{4(j-1)}L_j)^{1/2}$. Consequently
$$
N(\tau)\le\tau^{-4/3}h^4,\qquad N(\tau)\ge N(A)\ge c_0A^{-4/3}h^4\quad(\tau\le A). \tag{9}
$$

**Windows.** Fix $M\ge2$, put $\mu=2M$, let $\Lambda$ bound $\|\varphi\|_2$ and $a_0=(\Lambda+1)/\beta_M$. Take $0<\theta\le\beta_M/(4\mu^{2/3})$. Define $t_0=A$ and
$t_{j+1}=\mu^{-I_j}t_j$, where $I_j$ is the least integer with
$$
2^{I_j-1}>c_0^{-1/2}(A/t_j)^{2/3}\mu^{2/3}.
$$
The sets $\{t_{j+1}<g\le t_j\}$ are disjoint. Among the first $J\ge\Lambda^2/\theta^2$ of them one has $\sum\varphi^2\le\theta^2$.
By induction $I_j$ and $A/t_j$ depend only on $c_0,\mu,j$. The index $j<J$ may change along the sequence, but all
bounds below are uniform in $j<J$. Fix it for the given member, write $I=I_j$,
$\tau_i=\mu^{-i}t_j$ and $n_i=N(\tau_i)$ for $0\le i\le I$. All ratios $A/\tau_i$ are bounded by a constant depending on $M,\theta,\Lambda,c_0$ only.

Use (8) with $\tau=2\tau_{i+1}$, so $M\tau=\tau_i$ and $\tau/2=\tau_{i+1}$. Split its sum at $g=t_j$ and use Cauchy on both parts. The error is $o(1)n_0^{1/2}$ by (9). For $0\le i<I$,
$$
\beta_Mn_i^{1/2}\le(\|\varphi\|_2+o(1))\,n_0^{1/2}+\theta\,n_{i+1}^{1/2}. \tag{10}
$$
Let $m_i=(n_i/n_0)^{1/2}\ge1$. We claim $m_1\le2a_0$ once the $o(1)$ in (10) is at most one for all $i<I$. If not, (10) gives $m_{i+1}\ge\beta_M(m_i-a_0)/\theta\ge2\mu^{2/3}m_i$ for $i=1,\ldots,I-1$ by induction, so
$m_I\ge(2\mu^{2/3})^{I-1}$. But (9) gives $m_I\le c_0^{-1/2}(A/t_j)^{2/3}\mu^{2I/3}$. This contradicts the choice of $I_j$.

Now (10) at $i=0$ reads $\beta_M\le\|\varphi\|_2+o(1)+2a_0\theta$. Let the sequence run, then $\theta\to0$, then $M\to\infty$. This proves $\liminf\|\varphi\|_2\ge3\pi$ and (2). For two
chiralities add the two bounds on the common array, since $\pi_+$ and $\pi_-$ are orthogonal. ∎

As in #1592 the statement is uniform for common rates in (1). No normalization, center or profile is assumed, and no convergence of the gauge field or the mode is used.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
