# A stabilizer inequality with matter and the coupled four-matrix integral

[The joint small-mass limit](coupled_box.md) involves four constant gauge modes coupled to a complex vector, even for a theory without an explicit scalar mass. This note determines when their integral is finite, when it has a logarithm, and the probability law in each case. The result includes compact reductive Lie algebras and real orthogonal representations. It extends [the pure matrix calculation](matrix.md).

## 1. Counting the marginal directions

Let $\mathfrak g$ have dimension $d$ and a positive invariant metric, $W$ be a real orthogonal module of dimension $n$ and $E=W_{\mathbb C}$. Use the same symbol for an element of the Lie algebra and its skew action. Put
$$
 \mathfrak z_0=\{X\in Z\mathfrak g:XW=0\},\quad c_0=\dim\mathfrak z_0,\qquad
                \mathfrak g_e=\mathfrak z_0^\perp .
$$
Count the following directions over the Lie algebra. All dimensions of $W$ below are real before complexification.

* Count one for each $\mathfrak{su}(2)$ ideal acting trivially on $W$, denoting their number by $l_s$.
* Count one for each real plane $E_j\subset W$ on which some central generator rotates the plane and kills its orthogonal complement in $W$. Denote their number by $l_a$. Equivalently decompose the center on $W$ into rotation planes and a fixed summand. The weight in question must occur on just one plane and be outside the real span of all **other** weights, including their multiplicities. Reversing a plane orientation does not change the count.

Write $l=l_s+l_a$. In the second case the plane is preserved by the whole algebra, because all actions commute with that central generator. The derived algebra acts trivially there. With one chosen unit rotation $J_j$ on each plane its action has the form $\chi_j(X)J_j$. There is a unique $Z_j\in Z\mathfrak g\cap\mathfrak g_e$ acting by $J_j$ there and trivially on all other summands. The plane itself is intrinsic as the image of a rank-two central direction. Simultaneous skew diagonalization proves both descriptions and finiteness.

Remove the $l_s$ ideals from $\mathfrak g_e$ and take the common kernel of the $\chi_j$ in what remains. Call the result $\mathfrak g_r$, and put $W_r=(\bigoplus_j E_j)^\perp$. Then
$$
       \mathfrak g_e=\mathfrak g_r\oplus\bigoplus_{\alpha=1}^{l_s}
               \mathfrak s_\alpha\oplus\bigoplus_{j=1}^{l_a}\mathbb R Z_j .    \tag{1}
$$
This is a direct sum of ideals. It need not be metric orthogonal on the center. The reduced pair $(\mathfrak g_r,W_r)$ has no invisible center and neither type of counted direction. Indeed a further isolated plane or invisible central direction on it would already have the same action on $W$ by the kernel choice in (1), and a simple ideal acts trivially on the removed planes.

**Stabilizer inequality.** Take any Lie subalgebra $\mathfrak k\subset\mathfrak g$ and a $\mathfrak k$-invariant subspace $W_0\subset W$. Write $s=\dim\mathfrak k$, $n_0=\dim W_0$, $\mathfrak a=\{X\in Z\mathfrak k:XW_0=0\}$ and $c'=\dim\mathfrak a$. Use $l'$ for the same two counts on the smaller pair. Then
$$
                   D=d-s+n-n_0+2(c_0-c')\ \ge0.                            \tag{2}
$$
At equality a proper pair has $l'<l$.

**Proof.** The commuting skew maps of $\mathfrak a$ on $\mathfrak k^\perp\oplus W_0^\perp$ have joint kernel in the acting algebra $\mathfrak a\cap\mathfrak z_0$. They act trivially on $\mathfrak k\oplus W_0$. Each independent real weight needs a rotation plane of dimension two. This proves (2). At equality $\mathfrak z_0\subset\mathfrak a$ and the entire complement is a direct sum of planes with nonzero independent weights. Choose planes separately in the two summands and call those in $\mathfrak k^\perp$ the $P_i$.

By the weight addition rule each $P_i$ acts trivially on **all** of $W$. Indeed no difference of two weights there is a weight of $P_i$. Different $P_i$ commute since neither a sum nor a difference of their weights occurs in $\mathfrak g$. The action of $\mathfrak k$ preserves each plane, so $[\mathfrak k,\mathfrak k]$ acts trivially there. The bracket of an oriented orthonormal basis of $P_i$ is a nonzero vector $H_i$ in $\mathfrak k$, by pairing with the weight direction and invariance of the metric. It commutes with $\mathfrak k$ because that action on $P_i$ has trace zero, and it kills $W$. It acts trivially on all other $P_j$ by Jacobi. Thus $P_i+\mathbb R H_i$ is a three-dimensional compact simple ideal acting trivially on matter. In passing to $\mathfrak k$ it was replaced by its toral line.

A plane in $W_0^\perp$ is also preserved by $\mathfrak k$ and the $P_i$ kill it. Take the direction in $\mathfrak a$ dual to its weight and zero on every other weight in the complement. It kills all $P_i$, hence is central in $\mathfrak g$ and acts as an isolated rotation of this plane on $W$. The loss of the plane from $W$ has turned this direction invisible. This exhausts the complementary spaces. Removing an isolated weight cannot make a remaining dependent weight independent of its peers, since the removed weight was outside their span. The extra toral lines from the removed simple ideals kill all matter. Thus the smaller pair loses exactly one count for each removed plane and gains none. A proper pair loses at least one. This proves the assertion also if one of the two spaces is zero.

## 2. Integrability of the reduced model

Put $K(B)_{\mu\nu}=[B_\mu,B_\nu]$ for $\mu<\nu$, $Q(B)=\|K(B)\|^2$, $Bz=(B_\mu z)_\mu$. Use Lebesgue measure for the given real metrics and $d\gamma_n(z)=d^{2n}z/\pi^n$ on $E$ (with **no** Gaussian in this notation). For every $a,b,c>0$, $R\ge2$,
$$
 \int_{\substack{B\in\mathfrak g^4\\ \|B\|\le R}}\!\!dB
       \int_E e^{-a Q(B)-b\|Bz\|^2-c\|z\|^2}\,d\gamma_n(z)
                   \le C R^{4c_0}(1+\log R)^l .                              \tag{3}
$$
On the reduced pair the full integral is finite with a tail $O(R^{-2})$ or better in $B$. Polynomial moments of $K(B),Bz,z$ can always be included in these estimates by decreasing the three constants. We do not assert moments of arbitrary uncontracted $B$.

First separate the invisible center with its ball factor $O(R^{4c_0})$, then (1) with the fixed Jacobian. Comparable product balls suffice by equivalence of finite-dimensional norms. The neutral $\mathfrak s_\alpha$ factors have the logarithm of [matrix section 3](matrix.md#3-the-exact-logarithm-and-its-probability-law). For a plane the variables are $p\in\mathbb R^4$, $z_j\in\mathbb C^2$, with mixed norm $|p|^2\|z_j\|^2$. Integration of $z_j$ gives $(c+b|p|^2)^{-2}$, hence one logarithm. The remaining estimate is the reduced one.

Here is a simultaneous induction on $d+n$, with the zero pair immediate. For a reduced pair with $d=0$ the assertion is Gaussian. Otherwise use $B=T A$ on $1\le\|A\|\le2$ with $T$ a dyadic radius. Away from the commuting set there is exponential suppression in $T^4$. At a commuting $A^0$ let
$$
 \mathfrak k=\bigcap_\mu\ker\operatorname{ad} A_\mu^0,\qquad
                 W_0=\bigcap_\mu\ker(A_\mu^0|_W).
$$
This pair is proper because the reduced pair has zero invisible center and $A^0\ne0$. Use the same coordinates as [matrix section 2](matrix.md#2-convergence-away-from-the-marginal-case), conjugating $A^0+Z+Y$, $Z\in\mathfrak k^4$, with $Y$ in the $3(d-s)$ directions transverse to conjugation outside $\mathfrak k$. Rotate $z$ simultaneously. In these coordinates $Q(A)\ge c_1(\|Y\|^2+Q(Z))$ and the Jacobian is bounded.


Write $z=z_0+z_1$ in the two complexified summands for $W_0$. The action of $A^0+Z$ preserves both, and its column is bounded below by a positive constant on the second after shrinking the chart. Its first column acts by $Z$ on $z_0$. Therefore
$$
 \|(A^0+Z+Y)z\|^2\ge
        c_2(\|z_1\|^2+\|Zz_0\|^2)-C\|Y\|^2\|z\|^2.
$$
In the exponent the last loss, multiplied by $bT^2$, is absorbed by a fraction of $aT^4Q(A)$ on $\|z\|\le\epsilon T$ for small fixed $\epsilon$. The rest of the $z$ integral is exponentially small in $T^2$ by its Gaussian, even after paying the whole annulus volume. Integrate $Y$ at scale $T^{-2}$, $z_1$ at $T^{-1}$, then put $Z=B'/T$. Apply the induction hypothesis on $(\mathfrak k,W_0)$ with ball radius $O(T)$. The upper bound in the chart is
$$
          C T^{4d-6(d-s)-2(n-n_0)-4s+4c'}(1+\log T)^{l'}
                          = C T^{-2D}(1+\log T)^{l'}.                         \tag{4}
$$
Now $c_0=l=0$ so (2) forces $D>0$. In this application $d-s$ and $n-n_0$ are even by simultaneous skew diagonalization of the commuting tuple $A^0$. Thus $D\ge2$, enough for the stated tail after a finite cover and dyadic summation. This completes the induction, also when only matter, and no adjoint direction, is lost at the given commuting point.

## 3. Exact leading law with a confining potential

Let $V_0:E\to\mathbb R$ be continuous, $V_0(z)\ge c\|z\|^2-C$ for some $c>0$. Now integrate on $\mathfrak g_e^4$ only. Define the mass
$$
 \begin{aligned}
 J_r&=\int_{\mathfrak g_r^4\times (W_r)_{\mathbb C}}
    \exp\{-Q(B_r)/2-\|B_r z_r\|^2-V_0(z_r)\}\,dB_r\,d\gamma_{n_r}(z_r),\\
 J_c&=j_0^4 J_r\,(2\pi^2)^{l_a}
                  \prod_\alpha(32\pi^6\kappa_\alpha^{-6}),\quad
                                      n_r=\dim W_r .
 \end{aligned}                                                               \tag{5}
$$
Here $j_0$ is the absolute determinant of the one-copy addition map in (1) with the induced metrics on the reduced and simple subspaces and **ordinary** length in each coefficient of $Z_j$. Each $\kappa_\alpha$ is the bracket constant in an oriented orthonormal frame of the corresponding ideal. The potential $V_0(z_r)$ is the original one at the embedded vector with removed components zero, using the original metric even if the central splitting was not orthogonal. The integral is strictly positive and finite by (3).

For every continuous function $f$ of at most polynomial growth in the three indicated arguments,
$$
 \begin{aligned}
 &\lim_{R\to\infty}(\log R)^{-l}
 \int_{\|B\|\le R,\ B\in\mathfrak g_e^4}
 dB\int_E d\gamma_n(z)\,
 f\big(K(B),Bz,z\big)e^{-Q(B)/2-\|Bz\|^2-V_0(z)}
                   =J_c\,\mathbb E f(\mathsf K,\mathsf L,\mathsf Z).
 \end{aligned}                                                               \tag{6}
$$
Use the following independent draws.

* Draw $(B_r,z_r)$ from the normalized integrand of $J_r$. Set $\mathsf Z=z_r$, embedded with zeros.
* On the simple neutral three-dimensional factors draw the curvatures (6) of [matrix](matrix.md). Adjoin these to $K(B_r)$ to get $\mathsf K$.
* On each removed plane take independent uniform $u_j\in S^3$ and complex two-vector $w_j$ of density $e^{-\|w_j\|^2}d\gamma_2(w_j)$. Adjoin the four-vector $u_j\otimes J_j w_j$ to $B_r z_r$ to get $\mathsf L$.

**Derivation.** On a product cutoff for (1) the Gaussian majorant of (3) separates. On a charged plane use $p=r u$, $z_j=w/r$. At $r\ge1$ the radial Jacobian combined with $d\gamma_2$ is $dr/r$ times $2\pi^2$ with probability angular measure. The mixed term is $\|w\|^2$. At large $r$ the scalar component $w/r$ disappears while $p\otimes J_j z_j$ stays finite. The finite part $r\le1$ costs a bounded integral. Dominated convergence as each large radius tends to infinity followed by logarithmic averaging gives exactly the indicated mass and law. For a joint test one can discard the part with any of these radii bounded, which loses a logarithm, then use uniform convergence on compact sets of the observable variables. The same argument on the neutral simple factors uses the sphere calculation in [matrix (5)–(6)](matrix.md). The remaining integral converges and has all indicated moments by (3). A fixed polynomial in the observable variables is harmless by the decreased-coefficient bounds there. For an actual metric ball sandwich by product balls of radii $c_1R,c_2R$. Their limits for the positive majorant coincide, so the same leading result holds for any of the stated tests. The proof works with arbitrary fixed positive coefficients of $Q,\|Bz\|^2$ upon rescaling the corresponding integrals. In particular an annulus between two fixed multiples of $R$ is negligible after division by $(\log R)^l$.

For the Gaussian coefficients $1/2,1$ in (6), scaling $B\mapsto s B$ and comparing the cut integrals gives the virial test
$$
                \mathbb E\big(\|\mathsf K\|^2+\|\mathsf L\|^2\big)
                                           = 2(d-c_0).                       \tag{7}
$$
Indeed the logarithmic leading factor is unchanged at each fixed $s>0$. The identity for the limiting law is
$$
  \mathbb E\exp[-(s^4-1)\|\mathsf K\|^2/2-(s^2-1)\|\mathsf L\|^2]
                                             =s^{-4(d-c_0)} .
$$
Use $s\ge1$ and differentiate from the right, justified by the moments in (6). The charged plane alone contributes $\mathbb E\|w_j\|^2=2$. Omitting that plane because its rescaled scalar is zero would fail (7).
