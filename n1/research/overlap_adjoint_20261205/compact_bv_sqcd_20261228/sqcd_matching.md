# A scalar counterterm and a massless Yukawa prescription

Here is a zero-momentum one-loop calculation for [Regulator (7)–(8)](regulator.md#3-vectorlike-sqcd-with-exact-chiral-columns). It gives a definite scalar power divergence, a finite quartic mismatch and two choices with a controlled sign for the whole subtracted potential on D-flat backgrounds. The second has **zero bare soft mass** and a finite-range change to the Yukawa operator. It does not require a mass counterterm to order $g^2$. The [finite normalization and BV rules](sqcd_stability.md) describe how to implement both choices in the actual integral.

This is a calculation of the one-loop background functional, including an exact flat-link finite Pfaffian identity. We do not expand the full nonperturbative measure on a torus in a power series around trivial holonomy. Flat gauge modes and escaping matter make such a replacement problematic, as in [Localization](localization.md) and [Higgs limit](higgs_limit.md). There is no conclusion here about the all-order critical surface.

## 1. What to put in the integrand

Use any compact Lie group with the physical orthonormal basis of Regulator, one common $g$, any orthogonal matter module $W$, and zero superpotential. Write $H_a=i\,dW(T_a)$ on $E=W_{\mathbb C}$. At each site define
$$
 Y_{ai}=(\phi^\dagger H_a)_i,\qquad
 Q=2YY^\dagger,\qquad M=\operatorname{Re} Q,\qquad
 \mu_a=\phi^\dagger H_a\phi,\qquad C_E=\sum_a H_a^2.
$$
The symbol $Q$ in this calculation is a positive semidefinite color matrix. It is unrelated to the SUSY variation. We have $\operatorname{tr} Q=2\phi^\dagger C_E\phi$, and
$Q_{ab}-M_{ab}=i f_{ab}{}^c\mu_c$ for $[T_a,T_b]=f_{ab}{}^cT_c$. Thus $Q=M$ on every D-flat background, meaning $\mu=0$. Both transform by adjoint conjugation.

In (8) only, allow the following optional filter on the summed gluino column:
$$
    L_\lambda\longmapsto R_\alpha L_\lambda,\qquad
    R_\alpha=1+\alpha K_{\rm ad}^2,\qquad
    K_{\rm ad}=\sum_\nu(2-T_\nu-T_\nu^\dagger).                       \tag{1}
$$
The shifts are adjoint with the four spin seams. This stencil reaches at most two hops, acts as identity on the leading classical continuum term and has no effect on the free kinetic operator. It acts on both chiralities and on **both** members of the algebraic pair. Its zero-momentum multiplier is one. With $\alpha=0$ there is no change to the vertex.

For $p$ in the full Brillouin zone, set
$$
 \begin{aligned}
 u_i&=1-\cos p_i,\qquad c=\sum_i u_i,\quad K=2c,\quad k=c-1,\quad
 S=\sum_i\sin^2 p_i,\quad \omega=\sqrt{k^2+S},\\
 B&=1/K,\quad F=\frac{S}{4(\omega+k)^2}
               =\frac{\omega-k}{4(\omega+k)},\qquad
 X=F(1+\alpha K^2)^2,\\
 I_1(\alpha)&=\int(B-X),\qquad I_2(\alpha)=\int(B-X)(B+X).
 \end{aligned}                                                       \tag{2}
$$
Here and below $\int$ uses $d^4p/(2\pi)^4$ on $[-\pi,\pi]^4$. Combine the two terms in $I_2$ **before** removing an infrared cutoff. Their separate integrals diverge.

Add to the scalar **action** at each site
$$
      \boxed{\ \delta V_\alpha=-2g^2 I_1(\alpha)\operatorname{tr}Q
                       +g^4 I_2(\alpha)\operatorname{tr}Q^2\ }.      \tag{3}
$$
This enters the exponent with a minus sign. The two choices, with numerical values for convenience, are

| Vertex | $\alpha$ | $I_1$ | $I_2$ |
|---|---:|---:|---:|
| Original | 0 | 0.122363234926 | 0.030301940911 |
| Range two | 0.034708094245 | 0 by definition | 0.007522457093 |

The exact second choice $\alpha_*$ is the positive root of $I_1(\alpha)=0$. The decimals are quadrature estimates. The inequalities $0.0344<\alpha_*<0.0350$ and $I_2(\alpha_*)>0.0009$ have a separate outward certificate in section 4. In a defining $SU(N_c)$ pair $C_E=(N_c^2-1)/(2N_c)$ times identity, so the original one-loop induced mass squared for **each** squark is $+4g^2 I_1(0) C_E/a^2$ in physical units of spacing $a$. For example, for $SU(3)$ this is approximately $0.652604\,g^2/a^2$. The sign of the mass term in (3) is opposite.

The comparison we match uses the same scalar and gauge Hessians and replaces $X$ by $B$ in the fermion loop. This defines the finite subtraction scheme unambiguously, including away from the D-flat cone. On that cone the comparison determinant cancels identically. Away from the cone a multiple of the D-term and field and coupling normalizations still require a prescription.

## 2. Derivation with the actual half-overlap

At trivial links take a constant complex $\phi$. Keep the original kinetic operators of Regulator and first consider only the quadratic fermionic action in that background. On a finite torus the logarithm of the ratio of its full oriented Pfaffian to the value at $\phi=0$ is exactly
$$
          2\sum_{p\ {\rm AP}}\operatorname{tr}\log(1+g^2 X(p) Q).
                                                                    \tag{4}
$$
The AP sum has all four half shifts. To see the factors, the free half-overlap is $(1+(k+i\gamma\cdot\sin p)/\omega)/2$ and the contraction on the summed leg, with $C^{-1}$ removed, is
$$
      D^{-1}-1=-\frac{i\gamma\cdot\sin p}{\omega+k}.
$$
The subtraction of one is from the algebraic $-C$ block. In the determinant ratio one may restrict to the summed variables by $\det(1+AB)=\det(1+BA)$. The symmetric off-diagonal mass block on positive chirality is $(g/\sqrt2)(1+\alpha K^2)\left(\begin{smallmatrix}0&Y\\Y^T&0\end{smallmatrix}\right)$, with its conjugate on negative chirality. The propagator interchanges the chiralities and its square is $-4F$. Eliminating one chirality leaves two spin copies of the product of the mass matrix with its adjoint, multiplied by $4F$ with positive sign. The two color blocks of the product have identical nonzero eigenvalues, giving two further copies. Taking the Pfaffian square root leaves the factor two in (4). The determinant is strictly positive on the whole ray from $0$ to $\phi$. Continuity from the oriented empty coefficient therefore fixes the square-root sign. This proof allows any rank of $Y$ and any $W$. Omitting the algebraic variables would change (4).

For the background determinant take periodic gauge and scalar momenta with zero modes held out, Landau gauge on the nonzero modes and links $\exp(g A)$. Use the tree quadratic terms of the canonically normalized action. The smooth gauge collar, Haar Jacobian and ghosts have no scalar-dependent term at this order in the loop expansion. More explicitly, at fixed $g\phi$ the collar and Haar corrections to the free gauge Hessian are $O(g^2)$, one order beyond the determinant coefficient calculated here. The Faddeev–Popov operator at vanishing gauge background has no $\phi$ dependence. The mixed scalar and gauge term from the hop pairs a gauge field with a forward difference, so vanishes on the transverse subspace. The transverse Hessian is $K+g^2 M$ with three copies. For the real scalar coordinates $v=\sqrt2(\operatorname{Re}\phi,\operatorname{Im}\phi)$, write $h_a$ for the realification of $H_a$ and $U$ for the matrix of columns $h_a v$. Then $\mu_a=v^T h_a v/2$, $U^T U=M$, and the real Hessian of $\|\mu\|^2/2$ is
$$
         H_D=UU^T+\sum_a\mu_a h_a .
$$
Each $H_a$ has trace zero. Thus $\operatorname{tr}H_D=\operatorname{tr}M$ even off the cone. When $\mu=0$ its nonzero eigenvalues are those of $M$.

On this cone the boson logarithm per site at finite volume, relative to zero background, is $2V^{-1}\sum_{p\ {\rm per},\ p\ne0}\operatorname{tr}\log(1+g^2 B(p) M)$. The fermion contribution to the effective action is **minus** (4) divided by $V$. Their grids differ. In the infinite-lattice coefficient the two sums become integrals. This follows for fixed background by shell counting near zero for the integrable logarithms and for the first variation in $g^2$ by the same argument with $|p|^{-2}$. At quartic order we define the local mismatch on a common continuum momentum grid in the Brillouin zone, equivalently integrate the difference with a common small ball omitted and let its radius decrease. Taking the quartic derivative on each finite grid beforehand could leave a finite infrared term.

Consequently the full one-loop answer on D-flat backgrounds, and the difference from the specified comparison off the cone, is the sum over eigenvalues $z$ of $g^2 Q$ of
$$
 \begin{aligned}
         f_\alpha(z)&=2\int\left[\log(1+z B)-\log(1+z X)\right],\\
 f_\alpha(z)-2z I_1+z^2 I_2
           &=2 z^2\int\int_{X(p)}^{B(p)} t\,\frac{zt}{1+zt}\,dt .
 \end{aligned}                                                       \tag{5}
$$
The inner integral is oriented. The second equality is the exact twice-subtracted logarithm, with no expansion at a singular momentum. It shows what remains after (3).

For completeness on one simple factor put $\operatorname{tr}_E H_a H_b=T_E\delta_{ab}$ and $f_{ac}{}^e f_{bc}{}^e=C_A\delta_{ab}$. The quadratic identity $\sum_a H_a H_b H_a=(C_E-C_A/2)H_b$ follows from the double commutator. Hence
$$
 \begin{aligned}
  \operatorname{tr}Q^2&=\operatorname{tr}M^2+C_A\|\mu\|^2,\\
  \operatorname{tr}H_D^2&=\operatorname{tr}M^2+
       4\sum_b\mu_b\phi^\dagger(C_E-C_A/2)H_b\phi+2T_E\|\mu\|^2 .
 \end{aligned}
$$
With a common infrared cutoff the comparison has zero quadratic mass. Its quartic logarithm has coefficient
$$
 \begin{aligned}
 g^4\int B^2\left[\operatorname{tr}Q^2-
            \tfrac34\operatorname{tr}M^2-\tfrac14\operatorname{tr}H_D^2\right]
   =g^4\int B^2\left[\tfrac12(3C_A-T_E)\|\mu\|^2
                           -\sum_b\mu_b\phi^\dagger C_E H_b\phi\right].
 \end{aligned}                                                       \tag{6}
$$
This splits the group dependence into the familiar gauge and matter structures. It follows by formal Taylor coefficients of the Hessians at zero background with the infrared cutoff held fixed. We need no real logarithm of a possibly unstable scalar Hessian away from the cone. Equation (6) alone does not compute all wave or vertex renormalizations.


## 3. Sign and infrared behavior

The free symbol satisfies a useful sharp bound, up to the single omitted zero momentum:
$$
       \frac1{16}\le B-F
       =\frac{c^2+(2-c)(\omega-1)}{4c(c+\omega-1)}
       \le\frac7{16}.                                                \tag{7}
$$
In fact $1\le\omega\le\sqrt{1+3c^2/4}$ since $\omega^2=1+c^2-\sum u_i^2$. For $c\le2$ the upper bound follows from $\omega-1\le3c^2/8$ and for $c\ge2$ from $B\le1/4$. The lower bound amounts to $3c^2+(8-5c)(\omega-1)\ge0$. When $5c>8$ it suffices that $4\sqrt{1+3c^2/4}\ge5c-12$, immediate through $12/5$ and thereafter equivalent to $13c^2-120c+128\le0$ through $c=8$. At $c\le1$ one also has $B-F\ge1/4$ by subtracting the first two terms directly. The lower endpoint is attained at $(\pi,\pi,\pi,\pi)$ and the upper in the limit along a diagonal at zero.

In particular $I_1(0),I_2(0)>0$. Since $F K^2=O(|p|^2)$ near zero, $B-X$ remains bounded for every fixed $\alpha$ and the absolute integral of $|B^2-X^2|$ is finite. $I_1$ decreases strictly to minus infinity for $\alpha\ge0$, so the required $\alpha_*$ is unique. For the original action the second line of (5) is strictly positive at all $z>0$ by (7). For the filtered action finite momentum regions contribute with **both** signs, and section 4 gives the global bound
$$
  \boxed{\ f_{\alpha_*}(z)+z^2 I_2(\alpha_*)\ge
               \frac9{10000}\,z^2\frac{z}{4+z}\quad(z>0)\ }.          \tag{8}
$$
In particular the quartic counterterm both cancels the negative one-loop quartic mismatch and makes the tree scalar potential grow quartically on the charged space.

For either prescription the exact first nonanalytic remainder in (5) is
$$
              \frac{3}{64\pi^2}\,z^3\log(1/z)+O(z^3)
                             \qquad (z\downarrow0).                 \tag{9}
$$
Write $p=r\theta$ in a small ball. Uniformly in angle,
$B=r^{-2}+O(1)$ and $B-X=(2-\sum_i\theta_i^4)/4+O(r^2)$ by (7). In the inner integral after dividing by $2z^3$ replace $t^2/(1+zt)$ by $r^{-4}/(1+z/r^2)$. The error is $O(1+r^{-2})$ by the derivative bound $2t$ and the bounded width and endpoint errors. The error from the angular expansion is of the same order. Outside the ball everything is bounded. The spherical mean of $\sum_i\theta_i^4$ is $1/2$ and the normalized radial integral is $(8\pi^2)^{-1}\int r\,dr/(r^2+z)$. This proves (9). It also explains why expanding the two determinants through arbitrary orders and integrating the coefficients separately would fail.

## 4. Finite certificate for the filtered choice

Here are details of [sqcd_interval.py](sqcd_interval.py). The calculation is independent of the numerical Gauss estimates. It uses evenness and permutations, so integrates with normalized volume on $[0,\pi]^4$. Take $\alpha_l=344/10000$ and $\alpha_h=35/1000$. Put $r=1/4$ and let
$$
 \begin{aligned}
 P(t)&=\int_0^t 2u\min(1,u/r)\,du
        =\begin{cases}8t^3/3&t\le r,\\t^2-1/48&t\ge r,\end{cases}\\
 Q_0(t)&=\int_0^t 2u\max(1,u/r)\,du
        =\begin{cases} t^2&t\le r,\\8t^3/3+1/48&t\ge r,\end{cases}\\
 H(B,X)&=\min\{P(B)-P(X),\,Q_0(B)-Q_0(X)\}.
 \end{aligned}
$$
The ratio of $zt/(1+zt)$ to $zr/(1+zr)$ lies between $\min(1,t/r)$ and $\max(1,t/r)$. Thus the residual in (5) is at least $z^2 z/(4+z)$ times $\int H$. This handles the reversed interval when $B<X$. Also $H\le B^2-X^2$, it increases with $B$ and decreases with $X$. It suffices to certify
$$
       I_1(\alpha_l)>0,\qquad -I_1(\alpha_h)>0,\qquad
                   \int H(B,X_{\alpha_h})>9/10000 .                 \tag{10}
$$

Split each angle into $n=128$ equal intervals. All corners and midpoints have $u_i$ bounded by dyadic numbers at scale $2^{-46}$ by the cosine half-angle formula with integer square roots and reflection. Enumerate the $\binom{n+3}4$ ordered index multisets with their permutation counts, whose sum is $n^4$. Each cell has lower and upper $c$ denoted by $c_-,c_+$, and bounds $\omega_-,\omega_+$ by monotonicity of $1+2\sum_{i<j}u_i u_j$. We give the enclosures used on each.

**Mass integral.** If $c_-<1/8$ the grid has $c_+\le1$ (checked cellwise), so $0\le B-X\le7/16$ for either endpoint. Indeed at $K\le2$,
$$
   B-X\ge 1/4-2\alpha_h K-\alpha_h^2 K^3>0 .
$$
Else evaluate the midpoint by the monotone endpoint enclosure of numerator and denominator in $F=(\omega-c+1)/(4(\omega+c-1))$. To bound the midpoint error let $T=c-u_i$, $l=\omega+c-1$ and primes denote derivatives in $u_i$. Then
$$
 F'=-\frac{\omega^2-(c-1)T}{2\omega l^2},\qquad
 F''=-\frac{T}{2\omega l^2}
          -F'\left(\frac{T}{\omega^2}+\frac{2(1+T/\omega)}{l}\right).
$$
The first numerator equals $1+(1+u_i)T-\sum_{j\ne i}u_j^2$ and has absolute value at most $1+3c$. Use $c_+$ for $T,c$ on top, and $\omega_-,\omega_-+c_--1$ below. Let $R=1+4\alpha c^2$. The two derivatives of $R^2$ are $16\alpha c R$ and $16\alpha R+128\alpha^2 c^2$. Apply the product rule in absolute value to $F R^2$ and add $1/(2c_-^2),1/c_-^3$ for $B$. Call these two bounds $D_1,D_2$. In angle $p_i$ the second derivative costs at most $D_1+2u_{i,+}D_2$. Replacing the integral by the midpoint in one coordinate at a time therefore costs in cell average at most
$$
      \frac{(22/7)^2}{24n^2}(4D_1+2c_+D_2).
$$

**Stability integral.** If $c_+\le1$, take $B_-=1/(2c_+)$ and $d_0=1/4-2\alpha_h(2c_+)-\alpha_h^2(2c_+)^3$. Then $P(B)-P(X)\ge P(B)-P(B-d_0)=d_0(2B-d_0)$ since $B-d_0\ge1/4$. Use $d_0(2B_--1/4)$, a lower bound also when the cell reaches zero. Otherwise take $B_-$ as above and bound $X$ from above. Bound $S$ by summing the extrema of $1-(u_i-1)^2$ on the coordinate intervals. At fixed $c$, $F$ is increasing in $S$ when $c\ge1$ and decreasing when $c<1$. With $S$ fixed and positive the sign of the derivative of $X$ in $c$ is the sign of
$$
          8\alpha_h c\sqrt{(c-1)^2+S}-(1+4\alpha_h c^2).
$$
It is negative up to $4/3$ since $S\le4$. Thereafter the derivative of this expression divided by $8\alpha_h$ is $\omega+c(c-1)/\omega-c\ge2\sqrt{c(c-1)}-c\ge0$. Thus a maximum is at an endpoint. At a crossing of $c=1$ both choices of $S$ give $F=1/4$, and this interior point is covered by the decreasing first part. The cells with $c_-<1<c_+$ have $S_{\min}>0$ on this grid. With $S=0$ and $c>1$ the bound also holds by continuity. Evaluate the two endpoints with the appropriate $S$ extremum and take their maximum $X_+$. Use $H(B_-,X_+)$.

**Arithmetic and output.** The proof of (10) uses IEEE 754 binary64 elementary arithmetic with correctly rounded square root. The grid additions and subtractions defining $c,c-1$ are exact at the indicated scale. Other bounds use an outward adjacent representable number on each elementary operation, with exact powers of two left unexpanded. For each lower bound floor at scale $2^{32}$ before multiplying by the orbit size. The batch sum is exact in signed 64 bits since the absolute values before scaling are checked below 256, with at most $10^5$ terms of multiplicity at most 24. Finish in Python integers and divide by $2^{32}n^4$. The lower sums in the order of (10) are
$$
 \frac{644186173539899}{576460752303423488},\quad
 \frac{635236314324075}{576460752303423488},\quad
 \frac{1064324526540893}{1152921504606846976}.
$$
In particular even the last is greater than $0.0009$. By monotonicity in $\alpha$ and (10), this proves (8) and the lower bound on $I_2(\alpha_*)$.

## 5. Reproduction

```sh
python3 -I -B sqcd_matching.py --order 36 --z 0.1 1 10
python3 -I -B sqcd_interval.py
python3 -I -B -W error check_sqcd_matching.py -v
```

[sqcd_matching.py](sqcd_matching.py) handles the integrable singularity by choosing the largest normalized angle $s$, using the other angles divided by $s$ on a unit cube and the factor $4s^3$. It uses the difference in (7) before the near-zero multiplication. [The checks](check_sqcd_matching.py) compare (4) with dense oriented matrix integrals, in both column conventions, also off the D-flat cone, check the quartic Hessian and its group factors and run the independent sign certificate.
