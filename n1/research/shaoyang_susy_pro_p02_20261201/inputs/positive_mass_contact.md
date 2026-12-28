# Wilson Pfaffian positivity at nonnegative bare mass and the exact vacuum contact

**24 November 2026. Proposed Wilson E03 closing proof, subject to review.**

All fields, generators, gamma matrices, the charge matrix, clover
curvature, and the bare current are those fixed in
[`current_and_ward.md`](../../stage30_20261124/wilson/ward/current_and_ward.md).
In particular

\[
\begin{split}
D_W(m)&=m+4-\frac12\sum_{\mu=0}^3
 [(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger],\\
\gamma(F^a)&=\frac12\gamma^{\rho\sigma}F^a_{\rho\sigma},\qquad
S_\mu=\sum_a\gamma(F^a)\gamma_\mu\lambda^a
       =-\gamma^{\rho\sigma}\gamma_\mu
          \operatorname{tr}_{\mathbf2}(F_{\rho\sigma}\lambda).
\end{split}                                                    \tag{1}
\]

The canonically normalized supersymmetry current is `S_mu/g`.
The spectator used here is the row spinor

\[
 \sum_a\bar\lambda^a\gamma(F^a)
 =-\operatorname{tr}_{\mathbf2}(\bar\lambda F_{\rho\sigma})
       \gamma^{\rho\sigma},\qquad \bar\lambda=\lambda^T C.       \tag{2}
\]

The order of the two odd insertions is current first, spectator second.
Equations (1) and (2) fix both fundamental trace factors. A convention
that divides either insertion by two divides the contact below by the
same factor. The explicit formula below uses exactly (1)--(2).

## 1. A pointwise sign theorem on the nonnegative mass half-interval

The full oriented Gaussian is `Pf(C D_W(m))/Pf(C)`. Here `C` is
extended over every site and adjoint color; its dimension is `12V`.
No square root of a determinant is chosen as its definition.

In the explicit gamma representation of the pinned transfer theorem,
`C` and `gamma_5` are real, `C^2=-1`, `gamma_5^2=1`, they commute,
and `det(gamma_5 C)=1`. The exact identities are

\[
\begin{split}
 &(\gamma_5 C)\overline{\gamma_\mu}(\gamma_5 C)^{-1}
      =\gamma_\mu,\\
 &(\gamma_5 C)^T C(\gamma_5 C)=C.
\end{split}                                                    \tag{3}
\]

The real adjoint shifts, including the real temporal spin sign, therefore
give the full-matrix congruence

\[
 \overline{C D_W(m)}
   =(\gamma_5 C)^T(CD_W(m))(\gamma_5 C),\qquad m\in\mathbb R.
                                                                  \tag{4}
\]

The determinant of this congruence matrix on all site-color copies is
one. The Pfaffian congruence identity proves that the oriented
Pfaffian is real on every compact gauge configuration.

For `m>0`, unitarity of the shifts gives

\[
 \operatorname{Re}D_W(m)
  =m+\frac12\sum_\mu(T_\mu-1)^\dagger(T_\mu-1)\ \ge m.           \tag{5}
\]

Consequently `D_W(m)` is invertible for every positive real mass and
every compact field. At each fixed field the real polynomial
`Pf(CD_W(m))/Pf(C)` has no zero on the positive real axis, and its
leading term is `m^(6V)` with positive coefficient one. Its sign is
therefore positive throughout that axis. Continuity at zero proves

\[
 \boxed{\frac{\operatorname{Pf}(C D_W(m))}{\operatorname{Pf}(C)}>0
           \quad(m>0),\qquad
        \frac{\operatorname{Pf}(C D_W(0))}{\operatorname{Pf}(C)}\ge0.}
                                                                  \tag{6}
\]

The antiperiodic free field at identity links has no zero mode: a zero
of (5) at `m=0` would have to be constant under all four shifts, which
is incompatible with the temporal sign. Thus the zero-mass Pfaffian
is positive on a nonempty open set. Product Haar measure gives that
set positive measure. Multiplying by the strictly positive Wilson
gauge weight proves `Z_0>0`, also directly from the finite integral.

For `0 <= m <= 1/2592`, the normalized bosonic marginal is therefore
a probability measure on the complete compact gauge space. In
particular, for every bounded matrix-valued gauge function,

\[
 \left\|\frac1{Z_m}\int dU\,e^{-S_W/g^2}
       \frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
       M(U)\right\|\le\sup_U\|M(U)\|.                         \tag{7}
\]

This assertion is stronger than positivity of the integrated thermal
partition only on the stated nonnegative mass range. It does not
contradict possible negative background Pfaffians at negative bare
mass. No conclusion about the interacting critical mass is obtained.

## 2. Full Majorana contact, before any background division

The finite Berezin equation with `bar lambda=lambda^T C` is

\[
 \int d_C\lambda\,e^{-\lambda^TCD_W\lambda/2}
     (D_W\lambda)^a_\alpha(x)\bar\lambda^b_\beta(y)
 =\delta_{xy}\delta^{ab}\delta_{\alpha\beta}
      \frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}.       \tag{8}
\]

It is an equality of finite polynomials, including singular matrices.
Multiplying by the two curvature factors in (1)--(2) yields the
contact of the `gamma(F) D_W lambda` term in the exact current
divergence:

\[
 \delta_{xy}\left\langle\sum_a
                   \gamma(F^a(x))^2\right\rangle_m.           \tag{9}
\]

The Wilson term, the mass term, the Bianchi/product/force discrepancies,
and the point-split cubic term in the complete Ward identity have not
been removed by (8). Equation (9) identifies this contact, not the
vanishing of the full current divergence.

Take `epsilon_(0123)=1` and the existing convention
`gamma_5=gamma_0 gamma_1 gamma_2 gamma_3`. Clifford multiplication,
with all external spinor indices retained, gives the exact matrix

\[
\begin{split}
 \sum_a\gamma(F^a)^2
  &=-\frac12\sum_a F^a_{\mu\nu}F^a_{\mu\nu}\,\mathbf1_4
    +\frac14\epsilon_{\mu\nu\rho\sigma}
          \sum_aF^a_{\mu\nu}F^a_{\rho\sigma}\,\gamma_5\\
  &=\operatorname{tr}_{\mathbf2}(F_{\mu\nu}F_{\mu\nu})\,
       \mathbf1_4
    -\frac12\epsilon_{\mu\nu\rho\sigma}
       \operatorname{tr}_{\mathbf2}(F_{\mu\nu}F_{\rho\sigma})
       \gamma_5 .
\end{split}                                                    \tag{10}
\]

Terms sharing exactly one vector index cancel in pairs by the
Clifford anticommutator. Equal planes give the scalar term;
complementary planes give the oriented four-form term. This proves
(10) without deleting a spinor chirality.

For reflection in spatial axis `i`, the spin lift is exactly
`i gamma_5 gamma_i`. It has determinant one, preserves `C` by
congruence, conjugates `gamma_i` to its negative and leaves the other
three gamma matrices unchanged. It conjugates `gamma_5` to its
negative. The accompanying site permutation preserves Berezin
orientation because the site multiplicity is 12, an even integer.
The ordinary Wilson action and temporal spin prescription are
unchanged. Consequently this exact change of variables reverses
the second coefficient in (10), so its expectation vanishes.
This is a symmetry argument on the actual Wilson measure;
it is not a charge-zero or index-sector assertion. Exact lattice
translations make the scalar expectation independent of `x`. Hence
the zero-total-momentum contact matrix per site is precisely

\[
 \boxed{-\left\langle\sum_{a,\mu<\nu}
                   (F^a_{\mu\nu}(0))^2\right\rangle_m
                     \mathbf1_4.}                           \tag{11}
\]

For the canonical current `S_mu/g`, multiply (9)--(11) by `1/g`.
If the spectator too is divided by `g`, the factor is `1/g^2`.

Here zero total momentum means equal incoming and outgoing test
momenta. Their individual temporal momenta may be half-integer, as
required by the thermal spin structure; no constant thermal spinor
is assumed.

## 3. Uniform bound on the actual clover contact

Write any fundamental SU(2) matrix as
`u_0 1-i u^a sigma_a`, with `u_0^2+sum_a(u^a)^2=1`.
For the clover normalization of (1),

\[
 F^a_{\mu\nu}(x)=\frac12\sum_{p\in\mathrm{clover}_{\mu\nu}(x)}u_p^a,
 \qquad
 \sum_a(F^a_{\mu\nu}(x))^2\le4,
 \qquad
 \sum_{a,\mu<\nu}(F^a_{\mu\nu}(x))^2\le24.                 \tag{12}
\]

These bounds include every compact link field. Applying (7) gives
the same upper bound 24 for the scalar in (11), uniformly in gauge
coupling, mass in the stated interval, and volume. The pseudoscalar
term is retained pointwise until the actual symmetry average is taken.

## 4. Vacuum diagonal subtraction on arbitrary smooth tests

For clarity take a fixed physical four-torus with side `ell`, `V=N^4`
sites, and spacing `a=ell/N`, where `N` is divisible by three.
Both profiles may be sections with the thermal sign, or may be
supported inside a common temporal patch. Their product
`overline f h` is smooth and periodic. The contact paired with the
physically normalized divergence and spectator is exactly

\[
 -\left\langle\sum_{a,\mu<\nu}(F^a_{\mu\nu}(0))^2\right\rangle_m
       \sum_{x\in\mathbb Z_N^4}\overline{f(ax)}h(ax)\,
          \mathbf1_4.                                      \tag{13}
\]

There is no missing power of `a`: the two operator dimensions are
`9/2` and `7/2`, and the two physical volume elements contribute
`a^8`. In the contact term the Kronecker delta leaves one lattice
sum. The vacuum diagonal subtraction is

\[
 -a^{-4}\left\langle\sum_{a,\mu<\nu}
                   (F^a_{\mu\nu}(0))^2\right\rangle_m
       \int_{T^4}\overline f(x)h(x)\,d^4x\,\mathbf1_4.       \tag{14}
\]

To quantify the difference, use Fourier coefficients normalized by
`ell^(-4)` for the smooth periodic product. For any integer `r>4`,
the lattice sum kills every Fourier label except `N k`, and hence

\[
 \left|a^4\sum_x\overline{f(ax)}h(ax)
                  -\int\overline f h\right|
 \le\ell^4 N^{-r}
   \left[\sup_{k\in\mathbb Z^4}(1+|k|)^r
      |\widehat{\overline f h}(k)|\right]
   \sum_{k\ne0}|k|^{-r}.                                   \tag{15}
\]

The bracket is finite for every `r` because the product is smooth.
Combining (12)--(15) gives the explicit contact-subtraction error

\[
 24N^{4-r}
   \left[\sup_k(1+|k|)^r|\widehat{\overline f h}(k)|\right]
   \sum_{k\ne0}|k|^{-r}.                                   \tag{16}
\]

Choosing `r=6` gives a constant times `N^(-2)`. The same estimate
for `S_mu/g` has the extra factor `1/g`. Along the declared
trajectory `g_N^2=K/log N`, `K>0`, this is exactly a constant times
`sqrt(log N/K) N^(-2)`, which tends to zero. The current and
spectator each divided by `g` give `(log N/K)N^(-2)`.

The subtraction uses the Wilson measure's own exact contact mean.
No numerical evaluation of that nonperturbative mean is presumed.
This proves the stated single vacuum contact theorem. It provides
neither current conservation nor operator-valued contact identities
with arbitrary additional fermionic spectators.
