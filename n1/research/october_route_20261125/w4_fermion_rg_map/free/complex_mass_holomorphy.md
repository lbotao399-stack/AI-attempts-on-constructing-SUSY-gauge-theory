# Uniform complex-mass analyticity of the complete free Dirac family

Human operator: Li Botao. Proof author: GPT-6 Astra Pro, `closure_audit`, a separate agent from the author of `free_invariant_family.md`. Internal AI proof and review; no external human review is asserted. The family and source conventions are exactly equations (4)–(5) of that note, with `a = 1`, real `1/2 ≤ z ≤ 2`, and real momentum in the full four-dimensional Brillouin torus. The source kernel is note 15 at PR124 commit `17afe8b9a789252b287ff4faab11af546ad16052`.

## 1. Statement

The complete spinor-matrix symbol `D_{mu,z}`, including the adjoint colour identity, extends to a holomorphic function of the complex mass on

\[
|\mu|<\frac1{256},\qquad \frac12\le z\le2.
\tag{H1}
\]

The extension is continuous and periodic in real momentum, including `p = 0`, and obeys

\[
\sup_{p\in[-\pi,\pi]^4}\|D_{\mu,z}(p)\|
\le\frac{126}{47}<3
\quad\text{for }|\mu|\le\frac1{256}.
\tag{H2}
\]

Consequently it is holomorphic in the norm of continuous full-matrix symbols on the real torus. Sampling on any of the allowed finite thermal momentum grids preserves every bound, with constants independent of the volume. For every nonnegative integer `k`, Cauchy's integral formula gives

\[
\sup_p\left\|\frac{\partial^k D_{\mu,z}}{\partial\mu^k}(p)\right\|
\le
\frac{3\,k!}{(1/256-|\mu|)^k},
\qquad |\mu|<\frac1{256}.
\tag{H3}
\]

At zero mass the right side is `3 k! 256^k`. This is mass analyticity. It asserts no common complex-momentum strip for a difference of covariances.

## 2. Convergence and the pole that must be cancelled

Use the nonnegative image weights already appearing in the family,

\[
\prod_{\nu=0}^3
\left[\frac{2\sin(p_\nu/2)}{p_\nu+2\pi n_\nu}\right]^2.
\]

They sum to one by the exact Parseval identity in the author note. For real `p` in the chosen cube, every nonzero image has Euclidean length at least `pi`. The inequality

\[
\left\|
(\mu+i\gamma\cdot(p+2\pi n))^{-1}
\right\|
\le\frac1{|p+2\pi n|-|\mu|}
\tag{H4}
\]

holds whenever the denominator is positive: the massless Clifford contraction has smallest singular value `|p+2 pi n|`, and scalar perturbation changes it by at most `|mu|`.

For each nonzero coordinate of `n`, the corresponding weight is bounded by

\[
\frac4{\pi^2(2|n_\nu|-1)^2};
\]

for a zero coordinate it is at most one. Products of these bounds are summable on the image lattice. Together with (H4), this proves uniform absolute convergence and holomorphic mass dependence of the entire nonzero-image sum on the closed mass disk in (H1). It also permits termwise mass differentiation on every smaller disk.

The zero image is different: its covariance has poles when the matrix `mu + i gamma·p` is singular. These poles can approach zero mass with the real momentum. The Dirac operator must be continued after factoring this principal matrix; it is not valid to assert a uniform analytic disk for the covariance itself.

## 3. Small real momentum: exact cancellation of the principal mass poles

First suppose `|p| ≤ 1/4`. As in the author note, denote its zero-image weight by `w_0(p)`. The elementary sine bound gives

\[
1-w_0(p)\le\frac{|p|^2}{12}\le\frac1{192},
\qquad w_0(p)\ge\frac{191}{192}.
\tag{H5}
\]

On the domain where the principal inverse exists, factoring it on the left gives the following exact ordered formula:

\[
\begin{split}
D_{\mu,z}(p)
={}&\left[
I+\frac{\mu+i\gamma\cdot p}{w_0(p)}
\left\{
\frac z2 I+
\sum_{n\ne0}
\prod_{\nu=0}^3
\left[\frac{2\sin(p_\nu/2)}{p_\nu+2\pi n_\nu}\right]^2
(\mu+i\gamma\cdot(p+2\pi n))^{-1}
\right\}
\right]^{-1}
\frac z{w_0(p)}(\mu+i\gamma\cdot p).
\end{split}
\tag{H6}
\]

The matrix order is retained; different Clifford contractions have not been commuted. For complex mass, the norm of `mu + i gamma·p` is bounded by `|mu| + |p|`. Equations (H4)–(H5), `z/2 ≤ 1`, and `pi > 3` bound the perturbation inside the square brackets by

\[
\begin{split}
&\frac{65}{256}\frac{192}{191}
\left(1+\frac{1/192}{\pi-1/256}\right)\\
&<\frac{65}{256}\frac{192}{191}
\left(1+\frac{1/192}{3-1/256}\right)
=\frac{11525}{45076}<\frac12.
\end{split}
\tag{H7}
\]

The inverse in (H6) therefore exists holomorphically throughout the mass disk, including the previously excluded principal poles. Its norm is at most two. Hence

\[
\|D_{\mu,z}(p)\|
\le2\frac z{w_0(p)}(|\mu|+|p|)
\le4\frac{192}{191}\frac{65}{256}
=\frac{195}{191}<2.
\tag{H8}
\]

At `p = 0`, (H6) becomes the exact rational extension

\[
D_{\mu,z}(0)=\frac{z\mu}{1+z\mu/2}I.
\tag{H9}
\]

In particular it gives `D_{0,z}(0) = 0` and remains analytic across zero mass. No zero mode has been inserted into the actual finite thermal lattice; this is the continuous-symbol extension used for the coordinate maps.

## 4. Remaining real momentum: a uniform inverse perturbation

Now suppose `|p| ≥ 1/4`. Every image satisfies `|p + 2 pi n| ≥ |p|`. The exact continuum resolvent identity and (H4) give

\[
\begin{split}
\|D_{\mu,z}(p)^{-1}-D_{0,z}(p)^{-1}\|
&\le\frac{|\mu|}{z|p|(|p|-|\mu|)}\\
&\le\frac{2/256}{(1/4)(1/4-1/256)}
=\frac8{63}.
\end{split}
\tag{H10}
\]

At zero mass, the complete covariance has real part exactly `I/2`. Its smallest singular value is therefore at least `1/2`. Subtracting the perturbation in (H10) leaves the strict lower bound

\[
\sigma_{\min}(D_{\mu,z}(p)^{-1})
\ge\frac12-\frac8{63}=\frac{47}{126}.
\tag{H11}
\]

It follows that the full inverse is holomorphic on this real-momentum region and

\[
\|D_{\mu,z}(p)\|\le\frac{126}{47}<3.
\tag{H12}
\]

The two representations agree wherever the original covariance inverse is defined and therefore on their overlap by analytic continuation. Their uniform bounds and the uniformly convergent nonzero-image series give the norm-holomorphic continuous symbol claimed in (H1)–(H2). Cauchy's integral formula on the largest disk about a chosen mass contained in (H1), followed by the boundary limit, proves (H3).

## 5. Scope of the additional supplier

This proof strengthens the free reference-family regularity used by W4: its mass parameter can vary analytically through a symmetric neighborhood of zero, with explicit volume-independent constants and every image and spinor retained. Combined with the author's real-mass perturbation estimate, it is consistent with the signed fluctuation-gap window

\[
|\mu|\le\frac1{55296(2+\pi)^2}.
\]

The exact free evolution remains `mu → 3^j mu`, with the stated window checked at each current scale. This does not supply the interacting additive mass, the physical Ward response, gauge-background analyticity, the full source norm, or the final Berezin normalization. The ultraviolet construction milestones remain unchanged.
