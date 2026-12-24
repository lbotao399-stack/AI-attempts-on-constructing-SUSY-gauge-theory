# Spatial mixing on the complete hard fiber in the lifted measure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [signs (1)–(5)](overlap_hard_correlations_signs_dec24.md)
through **4a17d3e246e2c9bf489e4177808c9c07ef35390f**.
As in [the target](overlap_hard_correlations_target_dec24.md),
$E_c$ averages the hard links in their actual conditional law,
$E$ includes the coarse marginal of the same body weight.
All $L^p$ norms below use this joint probability. Functions
in this note are in the tree frame, before the independent
site frame rotations. Use bilinear covariance
$\operatorname{Cov}_c(F,G)=E_c(FG)-(E_c F)(E_c G)$.

## 1. A bound independent of the extent of the observables

For functions satisfying signs (2), with deterministic bounds
$L_F,L_G$ common to all the data, and each fixed $1\le p<\infty$,
$$
 \boxed{\begin{aligned}
 \|\operatorname{Cov}_c(F,G)\|_p
     &\le \frac{C_p}{\beta}
       \sum_{\substack{x,y\\\mathrm{cells}}}
                     L_F(x)e^{-c_p d(x,y)}L_G(y),\\
 \|F-E_c F\|_p &\le C_p\beta^{-1/2}
           \left(\sum_{x\ {\rm cells}} L_F(x)^2\right)^{1/2}.
 \end{aligned}}                                                       \tag{1}
$$
In particular these are uniform in cutoff, number of coarse
cells and $0\le m\le1$. They use the actual coefficient
first, before the norm over the coarse links. They make no
claim on the essential supremum over the coarse links or
a spectral gap for all functions in terms of their *mean*
squared gradient.

Take two copies with the same coarse data. The first line
follows from
$$
  2\operatorname{Cov}_c(F,G)
      =E_{c,\rm pair}[(F-F')(G-G')] .
$$
Condition as in [balls §1](overlap_hard_correlations_good_dec24.md).
At fixed signs the conditional expectation on the right is
the sum of the two single-history covariances and
$D_F(\sigma)D_G(\sigma)$ with
$D_F(\sigma)=M_F(\sigma)-M_F(-\sigma)$,
using the single-history means of signs §1.
The two covariances cost the stated bound deterministically
by balls (3), since there are at most 240 remaining links
per cell. The last two functions are odd under the total
sign reversal. Put
$$
        b_F(y)=\sum_{x\ {\rm cells}} L_F(x)e^{-c d(x,y)}
$$
using the exponent in signs (3), and similarly for $G$.
Conditional on the active lists, average first over independent
fair flips of their connected components at each sign vector.
This preserves the sign law and centers $D_F,D_G$.
For a component $J$ of the active lists let $S_J$ be the
union of the frozen sets with signs in $J$. The oscillation
of $D_F$ on flipping that component costs at most
$C\sum_{y\in S_J} b_F(y)$ by telescoping signs (3).
The conditional covariance on these flips therefore costs
at most
$$
   C\sum_{J\ {\rm components}}
        \left(\sum_{y\in S_J\ {\rm cells}}b_F(y)\right)
        \left(\sum_{z\in S_J\ {\rm cells}}b_G(z)\right).
$$
Indeed expose the independent flips successively and use the
product of the two bounded martingale increments at the same
step. This estimate is for the active lists. Only *after*
bounding it by a sum over connected pairs do we pass to the
dominating graph. Its additional random uniforms need not
respect the flip symmetry.

Take conditional expectation back to the coarse links.
Each pair indicator costs at most
$\Pr(\mathcal C(y,z))^{1/p}$ in $L^p$ by Jensen.
By signs (5) the cost of this whole term is at most
$$
 C_p e^{-c_p\beta^{2/3}}
      \sum_{\substack{x,y\\\mathrm{cells}}}
                    L_F(x)e^{-c'_p d(x,y)} L_G(y)
$$
by the exponential convolution bound. This proves the
first line of (1).

## 2. Centered moments

Take $p\ge2$. By conditional Jensen it suffices to bound
$\|F-F'\|_p$. For each sign choice the covariance proof on
balls also gives
$$
       \|F-M_F(\sigma)\|_{L^p(V_\sigma)}
                 \le C_p\beta^{-1/2}\|L_F\|_2 ,
$$
where $\|L_F\|_2$ uses cell counting. In fact the proof of
balls (3) with no exponential weight gives
$\operatorname{Var}_V f\le (C/\beta) E_V|\nabla f|^2$:
use the unweighted derivative flow and stationary
Cauchy–Schwarz on the two gradients at times zero and $t$.
For the passage to balls apply the extension and smoothing
there first to smooth tests, with convergence of gradients
in the interior. The boundary has measure zero.
Approximate Lipschitz tests in the same way. For a real
centered test $Y=F-M_F(\sigma)$ apply the inequality to
$|Y|^k$, $k\ge2$, to bound its $2k$ moment by
$$
   (E_V|Y|^k)^2+C k^2\beta^{-1}\|L_F\|_2^2 E_V|Y|^{2k-2}.
$$
Use induction and interpolation, and the two real parts
for complex tests. The multiplicity 240 is in the constant.

For $D_F$ the independent flips just used give an $L^p$
bound at most $C_p$ times the square root of
$$
 \sum_{J\ {\rm components}}\left(\sum_{y\in S_J\ {\rm cells}}
                                      b_F(y)\right)^2
 \le\sum_{\substack{y,z\\\mathrm{cells}}}
                b_F(y)b_F(z)\mathbf1_{\mathcal C(y,z)}.
$$
For the first assertion use the bounded differences
martingale in each real part. Its centered increment
of absolute bound $b$ has conditional exponential moment
at argument $t$ bounded by $e^{t^2b^2/2}$, by convexity
between $-b,b$. Multiply and integrate the resulting
Gaussian tail. Take the $L^{p/2}$ norm of the right side
after the domination. Signs (5) and the row sums bound
this by $C_p e^{-c_p\beta^{2/3}}\|L_F\|_2^2$.
Adding the two single-history fluctuations proves (1).

## 3. Derivatives of the collar without bounded increments

For later use let $U_p$ be a fine plaquette and take a
fixed number of hard or coarse differentiations of
$\log w(U_p)$ on the open support, possibly none. Call
the result $W_p$. For fixed moments it is bounded in
$L^p$ uniformly, by [masks (1)](overlap_hard_correlations_masks_dec24.md)
and the [angular log estimates](overlap_collar_rotations_dec20.md).
It need not be bounded near the edge of the support.
The singular part can be retained in the preceding covariance
proof as follows.

Choose a smooth cutoff equal to one for $E_p\le s_*/4$
and zero for $E_p\ge s_*/2$. The part multiplied by
this cutoff has bounded values and derivatives, supported
as a function of links on the incident cells. The remainder
vanishes at any face touching the remaining variables for
large $\beta$, by balls §1. It is therefore constant on
the product of balls. When nonzero it belongs to a single
frozen component. Its flip bound is the sum of the absolute
values on the two histories. These sums depend only on
the unordered restrictions and have uniformly bounded
moments of every fixed order by the original marginals.
This is true also with a fixed product of such remainders.
For a face meeting no remaining variable and using no
hard variable the value agrees on the two histories.

In (1) for one such remainder use $L_F=1$ on the incident
cells and zero elsewhere, with a constant depending on the
derivative order. Indeed the ball oscillations vanish and
in each connected-pair estimate one applies Hölder to
the random flip bounds and the dominating indicators,
using $2p$ in place of $p$ for those indicators. More generally,
for products of a fixed number of local factors, expand the
cutoffs first. On the balls any remainder is constant and the
ordinary bounds on the other factors are simply multiplied
by the maximum over the two assignments on each incident
frozen component. In (3) of signs the same constants apply
under interpolation, since a frozen face has only the two
original values. Single-history covariances and centered
moments use Hölder on the constants in the same way.
This gives (1) with the deterministic product-rule weights,
a possibly smaller $c_p$, and constants depending on the
fixed list length and derivative orders. No uniform
pointwise log derivative of the original bump is needed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
