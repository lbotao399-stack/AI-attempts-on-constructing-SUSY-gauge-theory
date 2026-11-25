# The finite-curvature homogeneous Wilson kernel on the infinite lattice

On $\mathbb Z^4$ let the original covariant shifts $T_\mu$ be unitary parallel transports followed by unit lattice translations, acting on the spin–color rows. Assume the squared holonomy chords summed over all elementary plaquettes are finite. If $u\in\ell^4$, $(I-T_\mu)u\in\ell^2$ in each direction, and the zero-bare-mass Wilson operator satisfies $D_0^*u=0$ distributionally, then $u=0$. The same holds for $D_0$.

**Exterior square.** Put $B_\mu=I-T_\mu$, $A_\mu=B_\mu^*B_\mu/2$, $S_\mu=(T_\mu-T_\mu^*)/2$, and $W=\sum_{\mu\;\mathrm{axes}}A_\mu$. In the Wilson convention $D_0=W+\sum_{\mu\;\mathrm{axes}}\gamma_\mu S_\mu$ (reversing all Clifford signs interchanges the two operators). Write $\|\nabla v\|_2^2=\sum_{\mu\;\mathrm{axes}}\|B_\mu v\|_2^2$. For compact $v$ supported on $|x|>R$, where $|x|$ is Euclidean lattice radius,

$$
              \|D_0^*v\|_2^2\ge(1-o_R(1))\|\nabla v\|_2^2 .           \tag{1}
$$

Indeed $A_\mu^2-S_\mu^2=2A_\mu$ exactly. In $D_0D_0^*$, the distinct-axis Clifford terms are commutators of $S_\mu,S_\nu$, and the mixed terms are commutators of $A_\mu,S_\nu$. For each distinct pair the remaining Wilson terms $A_\mu A_\nu+A_\nu A_\mu$ become $(B_\nu B_\mu)^*(B_\nu B_\mu)/2$ upon commuting the shifts of distinct axes. The errors are finite sums of products of bounded finite shifts with one commutator $[T_\mu^{\pm1},T_\nu^{\pm1}]$. Its two ordered paths differ by one adjoint plaquette chord. Thus each error form is bounded by $C\|F\|_{\ell^2(|x|>R-C)}\|v\|_4^2$ by Hölder, where $|F|$ is the plaquette chord norm. The scalar discrete Sobolev inequality and $|\,|v(x+\hat\mu)|-|v(x)|\,|\le|B_\mu v(x)|$ give $\|v\|_4\le C\|\nabla v\|_2$. For example multilinearly interpolate $|v|$ on its unit cubes: its continuum $L^4$ norm bounds the vertex $\ell^4$ norm below by positivity of the basis functions, and its derivative $L^2$ norm is bounded by the edge differences. Apply the usual four-dimensional Sobolev inequality. The square-summable curvature tail tends to zero. Dropping the positive distinct-axis squares proves (1).

**Exterior Hardy constant.** Choose a positive scalar lattice function $h(x)$ equal to $|x|^{-1}$ away from the origin. For the ordinary positive lattice Laplacian $-\Delta_{\rm lat}$, Taylor expansion of the paired unit shifts gives

$$
 \frac{-\Delta_{\rm lat}h(x)}{h(x)}=|x|^{-2}+O(|x|^{-4}).
$$

The exact scalar ground-state identity subtracts $\sum_x(-\Delta_{\rm lat}h)(x)|f(x)|^2/h(x)$ from the sum of squared edge differences and leaves the nonnegative sum $\sum_{xy\;\mathrm{unoriented\ edges}}h(x)h(y)|f(x)/h(x)-f(y)/h(y)|^2$. Apply it to $f=|v|$ and use the covariant edge bound above. Thus for the same supports

$$
                   (1-C/R^2)\|v/|x|\|_2^2\le\|\nabla v\|_2^2 .        \tag{2}
$$

**A weight with a uniform second derivative.** Fix $1/2<s<1$. For $r=|x|>0$ use $w_L(r)=r^s(1+r^2/L^2)^{-s/2}$, $L>1$. Then $0<w_L\le\min(r^s,L^s)$, $0\le w_L'/w_L=s/[r(1+r^2/L^2)]\le s/r$, and every Cartesian second derivative is bounded by $C_s w_L/r^2$ away from the origin. Let $\eta_R$ be a fixed smooth radial cutoff equal to zero for $r\le R+2$ and one for $r\ge2R$. For $v=\eta_R w_L u$, outside the inner transition annulus,

$$
 [D_0^*,w_L]u=-(\gamma\cdot\partial w_L)u+e_L,
 \qquad
 \|e_L\|_{2,\,r>2R+2}\le C_s R^{s-1}\|\nabla u\|_2
                                +(C_s/R)\|v/r\|_2 .                  \tag{3}
$$

To check the coefficient, in each commutator use $[T_\mu^{\pm1},w_L]u=(w_L(x\pm\hat\mu)-w_L(x))T_\mu^{\pm1}u$. Replace the shift of $u$ by $u(x)$ plus its covariant first difference. The first-difference coefficients are at most $C_s r^{s-1}$ there. Taylor expansion of the scalar increments at $x$ leaves $\pm\partial_\mu w_L$ with errors at most $C_s w_L/r^2$. The symmetric Wilson difference cancels its two first derivatives, and the antisymmetric Clifford difference retains coefficient one. The Euclidean Clifford relations give $|(\gamma\cdot\partial w_L)u|=|\partial w_L||u|\le s w_L|u|/r$. On the fixed inner annulus all additional terms have norm bounded by a finite $C_{R,u}$ independent of $L$.

For fixed $L$, (1)–(3) apply to $v$ by compact cutoff limits. Explicitly $\|\nabla v\|_2$ is finite: $w_L$ is bounded and its derivative decays as $O_{s,L}(r^{-3})$ at infinity, an $\ell^4$ multiplier there. A smooth cutoff $\zeta_M$ equal to one for $r\le M$, zero for $r\ge2M$, adds an error at most $C L^s M^{-1}\|u\|_{2,\,M-2<r<2M+2}\le C L^s\|u\|_{4,\,M-2<r<2M+2}\to0$. The bounded nearest-neighbor first differences also give convergence of the Wilson norms. Inequality (2) first supplies $v/r\in\ell^2$ by Fatou. Since $D_0^*u=0$ holds sitewise on this discrete lattice, (1)–(3) now give

$$
 (1-o_R(1))\|v/r\|_2
 \le \|D_0^*v\|_2
 \le (s+C_s/R)\|v/r\|_2+C_{R,u}+C_sR^{s-1}\|\nabla u\|_2 .           \tag{4}
$$

Choose $R$ large enough for the two coefficients to have a positive difference. The bound is uniform in $L$. Monotone convergence as $L\to\infty$ gives $\sum_{|x|>2R}|x|^{2s-2}|u(x)|^2<\infty$ and in particular

$$
 M^{-1}\!\sum_{M-2<|x|<2M+2}|u(x)|^2
       \le C_s M^{1-2s}\!\sum_{M-2<|x|<2M+2}|x|^{2s-2}|u(x)|^2
       \longrightarrow0 .                                             \tag{5}
$$

Finally use the real Wilson identity on $\zeta_M u$. The Clifford derivative is skew-adjoint; the range-one commutator has coefficients bounded by $C/M$ on that annulus. Thus

$$
 \tfrac12\|\nabla(\zeta_Mu)\|_2^2
  =\operatorname{Re}\langle\zeta_Mu,[D_0^*,\zeta_M]u\rangle
  \le C M^{-1}\!\sum_{M-2<|x|<2M+2}|u(x)|^2\longrightarrow0 .        \tag{6}
$$

Each fixed covariant first difference therefore vanishes. The norm of $u$ is constant on the connected lattice and $u\in\ell^4$ forces it to be zero. Reversing the Clifford sign leaves all estimates and the real identity intact.
