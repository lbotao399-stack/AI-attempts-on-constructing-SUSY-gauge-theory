# A logarithmic estimate for the compression at the physical height

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the original integral (1)](overlap_thermal_probe_target_dec24.md)
through **35305139d721566e87b44a82f53af3582a0a8150**.
The estimates here concern the test at the mass in the integral.
Write $t=m/\sqrt{1-m^2}$ and assume $e^{-B\beta}\le m\le e^{-b_0\beta}$
with $B>b_0>0$ fixed. In particular this includes the whole
[physical window (1)](overlap_thermal_probe_rows_dec24.md).
Keep $A=\Gamma D$, $V=N^4$ and $\ell=1+\log\beta$.

## 1. Charging the logarithm only on small singular values

Use the positive height $\omega=\beta^{-7/16}$ and put
$$
 f(y)=\frac{\omega^6}{(y+\omega^2)^3},\qquad
 \Phi(y)=-\log(1-f(y)),\qquad y>0.
$$
For a deterministic set of sites $I$, also denoting its
orthogonal projection including all slots by $I$, put
$M=I(A^2+t^2)I$ on its range. Then
$$
 \boxed{\displaystyle
  \mathbb E_m\operatorname{Tr} f(M)
   \le\mathbb E_m\operatorname{Tr}\Phi(M)
   \le C\,|\mathrm{sites}(I)|\,\ell^{53}\beta^{-7/4}.}             \tag{1}
$$
All traces count complex multiplicity. The rank bound of
[strip §1](overlap_thermal_probe_strip_dec24.md) would by
itself allow a loss of order $\beta$ in the logarithm.

Indeed $\Phi$ is decreasing and convex as a convex increasing
function of the positive convex function $f$. Use scalar
Jensen in each eigenvector of the compression, extended by
zero, and sum. Thus
$$
 \operatorname{Tr}\Phi(M)
     \le\operatorname{Tr}\big[I\Phi(A^2+t^2)I\big].
$$
After expectation the latter equals $|\mathrm{sites}(I)|/V$
times the expected full trace by translation with the original
spin transition. The inequality $f\le\Phi$ holds pointwise.

Write $x$ for an eigenvalue of $|D|$. From [physical counting (1)](overlap_path_spectrum_dec20.md),
blob **57d5f49c6b4ec5ebba4025ce433e681c31cd3d2b**,
$$
 \mathbb E_m\#\{x\le u\}\le C V(u^4+\ell^{53}\beta^{-5/2})
                    \qquad(0\le u\le1).
$$
This includes the exponentially small exceptional term.
For $x>\omega$ use $\Phi(x^2+t^2)\le C(\omega/x)^6$
and sum over doubling bands. The cost is $C V\omega^4$.
For $x\le\omega$ use $1-f(y)\ge y/(y+\omega^2)$.
Set $v=\exp(-\beta^{3/4})$. Counting through $\omega$
and integrating the count at $\omega e^{-s}$ from zero to
$\log(\omega/v)$ gives
$$
 \begin{aligned}
 \mathbb E_m\sum_{\substack{x\le\omega\\\mathrm{singular\ slots}}}
           \log\frac{2\omega^2}{\max(x,v)^2}
 &\le C V\left(\omega^4+
                      \beta^{3/4}\ell^{53}\beta^{-5/2}\right).
 \end{aligned}
$$
For $x\le v$ the further cost is at most
$\log^+(v^2/(x^2+t^2))$. With the singular values
$\sigma_x(D_z)^2=z^2+(1-z^2)x^2$, this is bounded by
$\log(\sigma_x(D_v)^2/\sigma_x(D_m)^2)$ since $v\ge m$,
$\sigma_x(D_v)^2\ge v^2$ and $\sigma_x(D_m)^2\le x^2+t^2$.
The same bound holds for the zero additional cost above $v$.
Therefore the expected remainder is bounded by
$$
 4\mathbb E_m\log(p_v/p_m)
       \le 4\log(Z_v/Z_m)\le 4\log(Z_v/Z_0)
       \le C V \ell^2\beta^{-7/4-1/100000}.                         \tag{2}
$$
The factor four uses the single Majorana power.
Use [the shortened ends §1 and (4)](overlap_scale_moments_dec22.md),
blob **781d930037524c02a7b5525428fdaa8e7f91022c**.
Its lower threshold $C_1\lceil\beta^{2/3}\rceil\ell$
is below $\log(1/v)=\beta^{3/4}$ eventually.
There is no condition on the spatial supports of low eigenvectors.
This proves (1).

## 2. Two inverses on the same set of sites

Let $\varphi$ be any real function of the sites with graph
Lipschitz constant at most one. Set $S=e^{c\omega\varphi}$,
$M_S=S M S^{-1}$ on $I$, with $c>0$ sufficiently small.
For any $h\ge1$ each of $M^{-1},M_S^{-1}$ is a sum of a matrix
of norm at most $C\omega^{-2} e^h$ and one of rank at most
$$
                   C\operatorname{Tr}\Phi(M)/h.                    \tag{3}
$$
The count uses the same unweighted trace even for large
$\max S/\min S$. This is the determinant argument of
[transmitted volume §§2–3](overlap_transmitted_volume_dec22.md),
blob **8924dc7f887f1ea70a737f5d5862f7dda4017548**,
applied to a compression of the square without deleting its
bottom eigenspace.

To check the conjugation after compression set
$Q=M+\omega^2$ on $I$. The exponential kernel of $A$ in
strip §2 and the two row sums give
$\|S A S^{-1}-A\|\le C c\omega$ on the full torus.
Use $I$ commuting with $S$ and
$\|A I Q^{-1/2}\|\le1$, $\|Q^{-1/2}\|\le1/\omega$.
Expanding the conjugated square, including the quadratic error,
gives
$$
 \|Q^{-1/2}(M_S-M)Q^{-1/2}\|\le C(c+c^2)\le1/2 .
$$
Consequently $(M_S+\omega^2)^{-1}=Q^{-1/2}L Q^{-1/2}$
with $\|L\|\le2$. Its operator norm is at most $2/\omega^2$
and its Schatten three norm is at most $2\|Q^{-1}\|_3$
by Hölder on both half powers. In particular
$$
       \|f(M_S)\|_1\le8\operatorname{Tr} f(M),
$$
where the subscript one means trace norm. For $G=1-f(M_S)$
the negative log determinant is exactly $\operatorname{Tr}\Phi(M)$
by similarity to a positive matrix. The sum of the positive
logs of its singular values is at most $\|f(M_S)\|_1$
by $\sigma_j(1-F)\le1+\sigma_j(F)$ in decreasing order.
Thus at most $9\operatorname{Tr}\Phi(M)/h$ singular values
are below $e^{-h}$. Now use
$$
 M_S^{-1}=G^{-1}\left[
 (M_S+\omega^2)^{-1}+\omega^2(M_S+\omega^2)^{-2}
                 +\omega^4(M_S+\omega^2)^{-3}\right].
$$
The bracket has norm at most $14/\omega^2$. Splitting the
inverse of $G$ at $e^h$ proves (3), including $S=1$.
Conjugating a remainder obtained first at $S=1$ would
introduce the condition number of $S$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
