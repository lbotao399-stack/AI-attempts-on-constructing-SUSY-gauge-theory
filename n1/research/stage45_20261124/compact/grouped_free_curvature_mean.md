# The complete grouped free gauge mean gains two curvature powers of length

**24 November 2026, Pacific date. Human operator: Li Botao.
AI author: GPT-6 Astra Pro, compact agent.
Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

This theorem concerns the actual repeated normalized averaged gauge
kernel. It is uniform in the starting depth, grouping depth, and
compatible finite volume. Every momentum alias, intermediate kernel
noise, gauge orbit, flat holonomy and color is retained. The conclusion
is about the full conditional mean of the fine curvature. A nonlinear
stationary history is a separate calculation.

The symbols \(F_{b,\mu}\), \(H_b\), \(K_{b,\mu\nu}\), \(t_L\),
\(\delta\), \(\sigma=\delta/8\), and \(M_K\) are those of
[the complete averaged family](../../stage35_followup_20261124/gauge/averaged_compact_block.md),
[its uniform strip](../../stage35_followup_20261124/gauge/averaged_free_locality.md),
and [the exact two-form factorization](../../stage35_followup_20261124/compact/loop_reference_realization.md).
In particular
\[
 H_b=\operatorname{curl}^{\dagger}\operatorname{diag}(K_b)
                   \operatorname{curl},\qquad
 |K_{b,\mu\nu}(z)|\le M_K
 \quad\left(\sum_\rho|\operatorname{Im}z_\rho|<\delta\right),
 \tag{1}
\]
where
\[
 M_K=8+\frac{38912}{(2/\pi)^{24}(4096\pi^2)^{-2}}.
 \tag{2}
\]
The stated strip has \(\delta\le(16384\pi)^{-1}\) and
\(\delta\le1/128\). Near the origin, where
\(\sum_\rho|z_\rho|\le1/32\), the sharper bound in (1) is eight.
The subscript \(b=3^j\) records the starting blocking factor.

## 1. Compose the original Gaussian histories

Group \(k\ge1\) actual scale-three blocks and put \(L=3^k\).
Use \(r\in\{0,\ldots,L-1\}^4\) for a fine offset in an \(L\)-cell.
For a coarse momentum \(z\), its complete fine aliases are
\[
 q=\frac{z+2\pi\ell}{L},\qquad
 \ell_\rho=-\frac{L-1}{2},\ldots,\frac{L-1}{2}.
 \tag{3}
\]
In the expressions below finite exponential sums define all removable
values of \(t_L\), including their value one at zero.

The exact block derivative consists of the average of translated
straight lines and a complete coarse gradient. The gradient cancels
when paired with the closed current \(H_{bL}\bar A\). On that current
the actual grouped derivative has multiplier
\(L t_L(q_\mu)\prod_\rho t_L(q_\rho)\).
Four-dimensional unitary Fourier normalization therefore gives the
following conditional fine mean, up to a full fine gauge gradient:
\[
 \frac1{L^3}\sum_{\ell}
 e^{iq\cdot r}\left[\prod_\rho t_L(-q_\rho)\right]
 \operatorname{diag}_{\mu}
        \big(t_L(-q_\mu)F_{b,\mu}(q)\big)H_{bL}(z)\bar A(z).
 \tag{4}
\]
Applying the fine curl removes this gauge ambiguity exactly. Equation
(4) can also be obtained with a positive full-space gauge regulator
and then by taking the normalized ratio. No gauge direction has
been deleted.

The covariance entering \(H_{bL}\) includes every noise already
present at depth \(b\) and every new noise in these \(k\) blocks:
\[
\begin{split}
 F_{bL,\mu}(z)={}&
 L^{-2}\sum_\ell
 t_L(q_\mu)t_L(-q_\mu)
 \prod_\rho t_L(q_\rho)t_L(-q_\rho)\,F_{b,\mu}(q)\\
 &+\sum_{s=0}^{k-1}3^{-2s}
   \sum_{n\in(\mathbb Z/3^s\mathbb Z)^4}
   t_{3^s}\!\left(\frac{z_\mu+2\pi n_\mu}{3^s}\right)
   t_{3^s}\!\left(-\frac{z_\mu+2\pi n_\mu}{3^s}\right)\\
 &\hspace{18mm}\times\prod_{\rho=1}^4
   t_{3^s}\!\left(\frac{z_\rho+2\pi n_\rho}{3^s}\right)
   t_{3^s}\!\left(-\frac{z_\rho+2\pi n_\rho}{3^s}\right).
\end{split}
 \tag{5}
\]
This follows by composing the finite exponential sums. It is an
identity for the actual flat Gaussian history; no corresponding
identity for nonlinear averaged group paths is being assumed.

## 2. Bound every nonzero alias

Write \(z=x+i\eta\), with \(x\) in the real principal momentum cube
and \(\|\eta\|_1<\delta\). For a nonzero centered alias let
\(m=\max_\rho|\ell_\rho|\). Its real fine momentum has Euclidean
norm at least \(\pi m/L\).

Consider every inner alias in the original \(b\)-scale formula for
\(F_b(q)\). Its real Wilson denominator is at least
\(4m^2/(b^2L^2)\). The elementary complex sine estimate used in the
pinned strip proof gives the relative perturbation bound
\[
 e^\delta\left(\frac{\delta}{m}
                         +\frac{\delta^2}{4m^2}\right)<\frac12.
 \tag{6}
\]
The total absolute averaging weight is at most
\(\exp(4\|\eta\|_1/L)<2\). The full noise sum has modulus at most
\((9/8)\exp(4\|\eta\|_1/L)<9/4\).
Since \(L^2/m^2\ge4\), these bounds imply the convenient uniform estimate
\[
                         |F_{b,\mu}(q)|\le\frac{8L^2}{m^2}.
 \tag{7}
\]
This includes \(b=1\), when the earlier noise sum is empty.

The sine formula and the finite sum at a removable zero give
\[
 |t_L(q_\rho)|\le\frac4{1+|\ell_\rho|},\qquad
 |t_L(q_\rho)|<2,\qquad
 |e^{iq\cdot r}|<2.
 \tag{8}
\]
Also
\[
 |e^{iq_\rho}-1|\le\frac{20m}{L}.
 \tag{9}
\]
For example, the real part of that coordinate has modulus at most
\(\pi(2m+1)/L\le12m/L\); the imaginary contribution is at most
\(2\delta/L<m/L\). The deliberately larger constant in (9) covers both.

At the coarse momentum, each difference factor has modulus less than
three. The complete absolute row sum of the matrix in (1) is therefore
at most \(9M_K\cdot6=54M_K\).
Taking the row sum after the fine curl in (4) and using (7)--(9)
bounds the complete nonzero-alias contribution by
\[
 17694720\,M_K L^{-2}
 \sum_{\ell\ne0}
 \frac1{\max_\rho|\ell_\rho|\prod_\rho(1+|\ell_\rho|)}.
 \tag{10}
\]
Here the numerical factor is exactly
\(2\cdot4^4\cdot2\cdot8\cdot20\cdot2\cdot54\).
It pays the phase, all four averaging factors, the extra directional
average, the covariance, the two curl entries, and the coarse row sum.

The full positive lattice series has the bound
\[
\begin{split}
 \sum_{\ell\ne0}
 \frac1{\max_\rho|\ell_\rho|\prod_\rho(1+|\ell_\rho|)}
 &\le8\sum_{n\ge1}\frac1{n(n+1)}
       \left(1+2\sum_{s=1}^n\frac1{s+1}\right)^3\\
 &\le8\int_1^\infty\frac{(3+2\log u)^3}{u^2}\,du\\
 &=1608.
\end{split}
 \tag{11}
\]
For the first inequality choose a coordinate and sign attaining the
maximum; its overcount is positive. On \([n,n+1]\),
\(\log(n+1)\le1+\log u\), and the integral of \(u^{-2}\) is
\(1/[n(n+1)]\), proving the second inequality. Thus (10) is at most
\[
                28453109760\,M_K L^{-2}<2^{35}M_K L^{-2}.
 \tag{12}
\]

## 3. Cancel the complete physical pole before taking its norm

In \(\|z\|_1\le1/32\), separate the \(\ell=0\) outer alias in (5).
For this paragraph put \(s_\mu=t_L(z_\mu/L)\) and
\(p=\prod_\rho s_\rho\). Define \(E_\mu\) by the exact identity
\[
 F_{bL,\mu}(z)
 =L^{-2}s_\mu t_L(-z_\mu/L)
          p\prod_\rho t_L(-z_\rho/L)F_{b,\mu}(z/L)
          +E_\mu(z).
 \tag{13}
\]
Then \(|E_\mu|\le3\). Indeed, after the finite sum composition, the
terms in \(E_\mu\) are a subset of the original nonphysical aliases
at scale \(bL\), together with a subset of the full noise terms.
The absolute estimates in the pinned near-zero proof bound these
two complete lists by \(8/105\) and \(9/7\), respectively. No term
has been dropped from (13).

For a nonzero momentum the complete gauge square completion gives
\[
 \operatorname{diag}(F_{bL})H_{bL}
 =I-\frac{(d_{+,\mu})_\mu
               (d_{-,\nu}F_{bL,\nu}^{-1})_\nu^{T}}
              {\sum_\rho d_{-,\rho}F_{bL,\rho}^{-1}d_{+,\rho}},
 \qquad d_{\pm,\mu}=e^{\pm iz_\mu}-1.
 \tag{14}
\]
Use
\((e^{iz_\mu/L}-1)s_\mu=d_{+,\mu}/L\).
Substitution of (13) in the physical term of (4), followed by its
fine curl, makes the row in (14) cancel. The result for a plane
\(\mu<\nu\) is exactly
\[
 \boxed{\quad
 \frac{L^{-2}e^{iz\cdot r/L}}{p\,s_\mu s_\nu}
 \left\{\operatorname{curl}(z)
          [I-\operatorname{diag}(E)H_{bL}(z)]\bar A(z)
 \right\}_{\mu\nu}.\quad}
 \tag{15}
\]
All inverse factors in (15) are finite exponential sums close to one.
This formula is holomorphic through every zero of the physical
Laplacian and defines the continuation of that complete alias.

In this domain \(|s_\mu-1|\le1/31\); consequently
the six inverse factors in (15) have product at most
\((31/30)^6<2\). Each curl row has sum at most \(1/31\), and (1)
with the near-zero bound eight gives
\(\|H_{bL}\|_{\rm row}\le8/961\).
Together with \(|E_\mu|\le3\) and the phase bound two, the complete
row in (15) is bounded by \(8L^{-2}\).

Away from that neighborhood it suffices to use a direct bound.
If \(\|\operatorname{Re}z\|_1\ge1/64\), then
\(|\operatorname{Re}z|_2\ge1/128\). The same complete Wilson-alias
estimate as in (6), now using this lower bound and
\(\delta\le(16384\pi)^{-1}\), gives
\[
 |F_{b,\mu}(z/L)|
       \le\frac{2\pi^2L^2}{|\operatorname{Re}z|_2^2}.
 \tag{16}
\]
The sum of the two fine-curl differences is at most
\(6|\operatorname{Re}z|_2/L\).
The phase, full average product and extra directional average together
cost at most eight. The remaining coarse row costs \(54M_K\).
Thus this physical-alias row is bounded by
\[
 \frac{5184\pi^2M_K}{L^2|\operatorname{Re}z|_2}
 \le663552\pi^2M_K L^{-2}<2^{24}M_K L^{-2}.
 \tag{17}
\]
The near and away domains cover the stated strip and agree by their
exact formula before continuation.

## 4. The complete periodic mean and its real-space locality

The sum of the curled rows of (4) is periodic in every coarse
momentum coordinate: a \(2\pi\) shift permutes all aliases, and its
wrap contributes only an integer fine Fourier period. Equations
(12), (15), and (17) therefore prove the uniform full-row estimate
\[
 \boxed{\quad
 \|\text{fine-curvature conditional mean symbol}\|_{\rm row}
          \le 2^{36}(1+M_K)L^{-2},
 \qquad \sum_\rho|\operatorname{Im}z_\rho|<\delta .
 \quad}
 \tag{18}
\]
It annihilates every coarse gauge gradient. The formula near zero
also shows it vanishes at zero momentum.

Shift each of the four Fourier contours by \(\sigma=\delta/8\) in
the appropriate sign. Every scalar edge coefficient at coarse
displacement \(y\) is bounded by
\[
          2^{36}(1+M_K)L^{-2}e^{-\sigma|y|_1}.
 \tag{19}
\]
The symbol in (18) is the actual map from all coarse link potentials
to fine curvatures. In particular no nonperiodic extension to six
independent coarse two-form arguments has been used to justify
this contour shift.

## 5. An actual connected curvature-to-curvature representation

Fix one fine offset and one output plane. Its coefficients (19)
form a closed exponentially summable current on coarse links.
For each oriented link \((y,\mu)\), take the coordinate-order path
from zero to \(y\), then this link, then the inverse coordinate-order
path from zero to \(y+\hat\mu\). In the coefficient sum the two path
terms cancel by the exact current divergence identity.
The remaining complete closed loop is filled by commuting that
single \(\mu\)-edge through the later-coordinate parts of the path.

This uses at most \(|y|_1\) elementary plaquettes. Its complete
connected support has at most \(4(|y|_1+1)\) sites. Hence the mean
admits an exact linear combination of actual coarse plaquette
curvatures, with these declared supports and the bound (19).
Absolute convergence follows from its first distance moment.

For completeness, let \(0<a\le\sigma/8\) and
\(q=\exp[-(\sigma-4a)]\). The three exact geometric sums used below are
\[
\begin{split}
 S_0(q)&=\sum_yq^{|y|_1}
                      =\left(\frac{1+q}{1-q}\right)^4,\\
 S_1(q)&=\sum_y|y|_1q^{|y|_1}
                      =\frac{8q(1+q)^3}{(1-q)^5},\\
 S_2(q)&=\sum_y|y|_1^2q^{|y|_1}
                =\frac{8q(1+q)^2(1+8q+q^2)}{(1-q)^6}.
\end{split}
 \tag{20}
\]
Summing the four input orientations, the plaquette filling choices,
and all translates of a support that can contain a specified root
costs at most \(16(|y|_1+1)^2\). Paying also all six output planes
and all three adjoint color coordinates gives the convenient
simultaneous row and rooted support constant
\[
 \boxed{\quad
 M_{\rm curvature}(a)=
 288\cdot2^{36}(1+M_K)e^{4a}
             [S_2(q)+2S_1(q)+S_0(q)].
 \quad}
 \tag{21}
\]
The resulting complete coefficient bound is
\(M_{\rm curvature}(a)L^{-2}\), for every fixed fine-cell offset.
The maximum over those offsets has the same bound. Summing all
fine offsets in an action has its actual \(L^4\) multiplicity;
that factor is not included secretly in (21).

On a torus, periodize the entire cover representation, keeping
each path and winding separately. Positive absolute sums do not
increase. A commuting flat background is gauged to identity on
the cover; every retained winding then supplies its actual adjoint
holonomy. The same bounds hold. All three color coordinates remain.

## 6. The precise linear contraction this supplies

For a scalar term with three marked curvatures and its remaining
coefficient frozen at the flat field, insertion of the complete
linear mean gives three factors from (21). Passing from fine
sites to coarse cells costs \(L^4\). A root can lie in the original
declared support or in one of the three attached mean supports.
The complete corresponding rooted norm is therefore bounded by
\[
                        4M_{\rm curvature}(a)^3L^{-2}
 \tag{22}
\]
times its incoming coefficient norm at the reserved support
exponent. The union of the original support and the three
attached supports is connected, so the support weights multiply.
This is an exact norm estimate for that linear substitution.

Choose the preliminary exponent \(a_0=\sigma/8\), independently of
\(L\). One fixed grouping can make both (22) and the separately proved
full fermion mean small: choose a power of three satisfying
\[
        L\ge3^{64},\qquad L^2\ge128M_{\rm curvature}(a_0)^3.
 \tag{23}
\]
All constants in (23) are independent of the cutoff, starting
depth and volume. For example choosing the exponent to be
\(64+\lceil\log_3(1+128M_{\rm curvature}(a_0)^3)\rceil\)
is sufficient. After \(L\) is fixed, intersect \(a_0\) with the
positive support exponents required by the other grouped components.
Decreasing \(a\) decreases the positive majorant in (21), so (23)
remains valid. This order does not solve for \(L\) using an exponent
that itself depends on \(L\).

## 7. What remains for a nonlinear scalar output

The complete ordered-word identity in
[three_curvature_word_remainder.md](three_curvature_word_remainder.md)
keeps every higher compact degree in the unmarked coefficient.
To apply (22) to that entire function one must bound the
coefficient's actual nonlinear composition and the nonlinear
curvature part of the stationary history. Those are not supplied
by a Hessian estimate. The full twenty-one curvature coefficients,
including the orientation-odd channel invisible to a summed
quadratic Hessian, and all winding information must be extracted
and retained before an irrelevant norm is asserted.

In particular the present proof does not replace the actual
intermediate gauge fields by one fine-link path average. It gives
the exact linearization of their complete history. It does not
prove that physical nonlinear outputs satisfy the next C12 input
class or complete C15.
