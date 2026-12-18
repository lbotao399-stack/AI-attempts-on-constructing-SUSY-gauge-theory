# Strength-averaged Dirichlet control without a mark Hessian

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization. OpenAI Codex `/root`, with the
strength-averaging reduction contributed by `/root/chiral`, 18 December
2026. This note continues PRs #625--#628.

**Status.** Averaging the exact positive-strength family over one fixed
logarithmic strength interval bounds the unnormalized complete bounded-mark
Dirichlet integral, for each physical link derivative, by an endpoint-strength
complete-physical-source matrix-derivative moment.
That estimate has no terminal-rank loss, inverse-strength power, mark
Hessian, density-zero boundary term, or discarded-mean omission; normalizing
the joint strength law pays only the fixed terminal polynomial degree. A
strict margin for the joint
strength-averaged mean mark, or a uniform bound proving that margin, remains
open. No C14--C18 gate, interacting limit, or score is claimed.

## 1. Exact relative-strength polynomial

Fix a physical endpoint strength `a` with `0<a<=1`, one translated physical
origin, and a gauge field on the positive endpoint chart. Count the squared
singular values of its actual endpoint terminal quadratic once per quartet:

\[
 0\le v_1,\ldots,v_l\le1,\qquad l=3\cdot32^4.
\]

For relative strength `0<t<=1`, put

\[
 f_i(t)=v_i+t(1-v_i),\quad
 g(t)=\prod_{i=1}^l f_i(t),\quad
 p_{at}=p_a g(t),                                             \tag{1}
\]

and retain the complete physical bounded mark

\[
 m(t)=\sum_{i=1}^l{t(1-v_i)\over f_i(t)}
      =t\,\partial_t\log p_{at}.                              \tag{2}
\]

Equation (1) is the exact chiral quartet factorization of #625, now based at
the endpoint `a`; it follows from
`v_i(a)=v_i(1)/[v_i(1)+a(1-v_i(1))]`. Every transported source, charged
sector, thermal seam and image multiplicity remains in `p_a` and the full
quartet list. No new probe or altered vacuum is introduced.

Let `X` be a left-invariant derivative of one actual gauge link. On a
regular spectral chart define

\[
 \mathcal B_X=\sum_{i=1}^l{(Xv_i)^2\over v_i(1-v_i)}.          \tag{3}
\]

Endpoint terms use the continuous tangent value. For a differentiable
terminal-circle path, `Xv_i=0` at `v_i=0,1`, and (3) extends by approximation
across degeneracies.

## 2. Pointwise rank-free strength integral

Differentiating (2) in the gauge direction gives

\[
 Xm(t)=-\sum_i{t\,Xv_i\over f_i(t)^2}.                         \tag{4}
\]

Cauchy--Schwarz with the weights in (3) yields

\[
 {g(t)(Xm(t))^2\over t}
 \le \mathcal B_X\sum_i g_{-i}(t)
 {t\,v_i(1-v_i)\over f_i(t)^3},                              \tag{5}
\]

where `g_{-i}` is the product with the `i`th factor removed. The scalar
factor is an exact derivative:

\[
 {t\,v_i(1-v_i)\over f_i(t)^3}
 ={d\over dt}\left[{(1-v_i)t^2\over2f_i(t)^2}\right].         \tag{6}
\]

For `0<v_i<=1`, integrate (6) by parts. Since `g_{-i}` is increasing and
`f_i<=1`,

\[
 \begin{aligned}
 \int_0^1g_{-i}{t\,v_i(1-v_i)\over f_i^3}\,dt
 &\le {1-v_i\over2}
 -{1-v_i\over2}\int_0^1t^2g_{-i}'(t)\,dt\\
 &=(1-v_i)\int_0^1t g_{-i}(t)\,dt .                          \tag{7}
 \end{aligned}
\]

For `v_i=0` the left side vanishes, so (7) remains valid. Summing (7),
using `g'=sum_i(1-v_i)g_{-i}`, and integrating once more gives

\[
 \sum_i(1-v_i)\int_0^1t g_{-i}\,dt
 =1-\int_0^1g(t)\,dt\le {l\over l+1}.                        \tag{8}
\]

The last inequality uses the nonnegative coefficients of the degree-`l`
polynomial `g` and `g(1)=1`. Therefore

\[
 \boxed{\quad
 \int_0^1 {g(t)(Xm(t))^2\over t}\,dt
 \le {l\over l+1}\,\mathcal B_X .
 \quad}                                                       \tag{9}
\]

The constant is below one despite the number of terminal quartets.

## 3. Physical matrix bound and complete-law integration

Write the endpoint terminal circle matrix as `A_a`. Since `2A_a-1` is
unitary, an instantaneous eigenphase `phi_i` satisfies
`v_i=cos^2(phi_i/2)`. Hence

\[
 {(Xv_i)^2\over v_i(1-v_i)}=(X\phi_i)^2.
\]

The four members of each quartet cancel the factor `1/4` in
`XA_a=X(2A_a-1)/2`. Off-diagonal eigenvector motion only increases the
Hilbert--Schmidt norm. Thus, first on regular charts and then by lower
semicontinuity,

\[
 \mathcal B_X\le\|XA_a\|_{\rm HS}^2.                         \tag{10}
\]

Let

\[
 Z_u=\int p_u\,d\mu_\beta,\quad
 A_X(u)=E_u[(Xm_u)^2],\quad
 R_X(a)=E_a\|XA_a\|_{\rm HS}^2.                              \tag{11}
\]

Multiply (9) by the endpoint density and integrate the complete gauge law.
Null endpoint bodies contribute zero. The result is

\[
 \boxed{\quad
 \int_0^a Z_u A_X(u){du\over u}
 \le {l\over l+1}Z_aR_X(a).
 \quad}                                                       \tag{12}
\]

This is one power of the complete physical density. Since every total
variance, including the variance of every discarded conditional mean, is at
most the second moment `A_X(u)`, (12) retains all those fluctuations. It
does not require the square-Hessian supplier of #627 or a weak zero-set
boundary condition. Equation (12) is for one `X`. Summing it over all links
can introduce an extensive factor unless the corresponding sum of
`R_X(a)` is controlled separately. No strength-one derivative moment or
uniform full-lattice Dirichlet form is proved.

## 4. A joint-strength normalization criterion

Fix one number `0<r<1` independently of the cutoff and define

\[
 T_{r,a}=\int_{ra}^a Z_u{du\over u}.                           \tag{13}
\]

Normalize `p_u dmu_beta du/u` on this interval to a single joint law and
denote its mean mark by

\[
 \overline d_{r,a}={1\over T_{r,a}}
 \int_{ra}^a Z_u E_u[m_u]{du\over u}.                         \tag{14}
\]

Write the exact partition polynomial as

\[
 Z_u=Z_0+\sum_{j=1}^l c_j u^j,\qquad c_j\ge0.                 \tag{15}
\]

Termwise integration gives

\[
 T_{r,a}\ge {1-r^l\over l}Z_a,                               \tag{16}
\]

and, because `E_u[m_u]=u Z_u'/Z_u`,

\[
 \int_{ra}^a(1-E_u[m_u])Z_u{du\over u}
 \le Z_0\log {1\over r}.                                    \tag{17}
\]

Consequently the fixed joint margin

\[
 \overline d_{r,a}\le1-\delta,\qquad\delta>0,                \tag{18}
\]

implies directly

\[
 \boxed{\quad
 {Z_a\over Z_0}\le
 {l\log(1/r)\over\delta(1-r^l)},\qquad
 {Z_1\over Z_0}\le
 1+a^{-l}\left[{l\log(1/r)\over\delta(1-r^l)}-1\right].
 \quad}                                                       \tag{19}
\]

Thus a strict margin in one fixed joint strength interval controls the
original unrestricted normalization; strengths are not selected separately
for different cutoffs. This is a single auxiliary family of the same
physical source, not pooling between construction routes.

Combining (12) and (16), its joint Dirichlet energy obeys

\[
 E_{r,a}[(Xm)^2]
 \le {l^2\over(l+1)(1-r^l)}R_X(a).                            \tag{20}
\]

If cyclic transport supplies `R_X(a)=O(beta^(-3/50))` for a fixed `X`, the
corresponding joint energy retains the full `beta^(-3/50)` power. The same
statement for a sum of link directions requires that summed input bound. A
later physical Poincare or prediction estimate may use (20) to prove (18),
but no such uniform estimate is asserted here.

## 5. Kernel and resonance scope

The strength integral includes `t=0` only as an endpoint of measure zero.
Exact terminal kernels give `v_i=0`; their term in (5) vanishes, while their
factor remains in `g`. No inverse singular value is introduced. Common body
zeros are multiplied by `p_a` before integration and require no mark Hessian.

This distinction is material. The exact one-quartet circle fixture

\[
 A={1\over x^2+y^2}
 \begin{pmatrix}x^2&xy\\-xy&x^2\end{pmatrix}\otimes1_2,
 \quad p_u=x^2+uy^2,
 \quad m_u={uy^2\over x^2+uy^2}                               \tag{21}
\]

has finite density-weighted `(Xm)^2` but a logarithmically divergent
density-weighted `(X^2m)^2` near the common zero. It obeys
`Re A=A^*A` and the exact quartet factorization. It is a finite-algebra
stress test, not evidence that the physical gauge law realizes the local
chart. Equation (12) remains applicable whereas the `L^2` Hessian route
does not.

Thermal resonance can enlarge `R_X(a)` and remains open. Charged-sector
saturation and all image multiplicities remain in (1), (11) and (15). A
persistent noncontact contribution at fixed relative strength still needs
at least `beta^(3/50)` cyclic growth to defeat the proposed input. The
extensive clipped-pressure error does not bound `R_X(a)` or prove (18).

## 6. Reproduction

Run

```sh
python3 n1/research/overlap_adjoint_20261205/check_overlap_strength_averaged_dirichlet_dec18.py
```

The checker verifies (4)--(9) on deterministic and random complete quartet
lists, the terminal-circle Fisher constant in (10), the coefficient
inequalities (16)--(19), a nonzero discarded-mean variance, and the angular
quartet's finite Dirichlet but logarithmically divergent Hessian moments.

## 7. Independent review

- Technical review: `/root/averaged_comparator_technical`, PASS after
  independently checking the weighted Cauchy inequality, integration by
  parts and `l/(l+1)` constant, kernel endpoints, terminal-circle Fisher
  constant, change of strength, coefficient inequalities and checker output.
- Scope review: `/root/averaged_comparator_scope`, SCOPE PASS after requiring
  and checking the endpoint-strength terminology and the explicit per-link
  versus extensive-sum qualification. The review also checked the complete
  physical source, zero-body and kernel treatment, thermal-resonance limit,
  charged/image sectors, discarded means, no-pooling statement, and
  no-gate/no-score conclusion.



