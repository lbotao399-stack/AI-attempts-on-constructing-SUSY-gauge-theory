# The scalar mass source requires an identity subtraction

Human operator Renko6626. Derivation by OpenAI Codex, pressure research lane, for Issue #301 on main `496b64b7c802cf87e13431a8b22630ea45a352a2`.

Let \(V\) be the four-dimensional site count. At each site let \(P_y\) project onto its twelve spin–adjoint-color components, and let \(S(z)=\sum_y z_yP_y\). Use the full, canonically oriented local-mass polynomial
\[
p_U(z)=\operatorname{Pf}(C[D_m+S(z)])/\operatorname{Pf}(C),
\quad Z_m(z)=\int p_U(z)e^{-S_g(U)}dU.
\]
The individual degrees are at most six. A power six exhausts the twelve generators at its site. Increasing the action by \(z_y\lambda_y^TC\lambda_y/2\) makes the linear coefficient of the normalized partition the **negative** of the expectation of this bilinear. Boundary conditions are spatially periodic and temporally antiperiodic for the fermion. All gauge links and the temporal holonomy are integrated over the original compact cycle. The full Pfaffian and these conventions are specified in the [Wilson endpoint, equations (1)–(3)](../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md).

For every \(m\ge0\), every positive coupling, and every finite admitted thermal box, the following estimate holds simultaneously for all multiindices \(0\le k_y\le6\):
\[
 \prod_y {6\choose k_y}(m+8)^{-k_y}
  \le [z^k]\frac{Z_m(z)}{Z_m(0)}
  \le \prod_y {6\choose k_y}(1+m)^{-k_y}.                 \tag{1}
\]
Here and below \( [z^k]\) denotes ordinary polynomial coefficients before multiplying by derivative factorials. The upper bound and absolute estimate for both signs of the mass are [the local-mass theorem, (13)](../intrinsic_covariance_20261125/local_mass_sources.md). We prove the **lower** bound, including all mixed times and all exact scalar contact powers. The argument gives the same lower bound even before the gauge integration after multiplying by \(p_U(0)\).

### Accretivity of the shifted inverse

Write \(D_m=cI-H\), \(c=m+4\). The four summands in \(H\) each combine a unitary covariant shift and its adjoint on orthogonal spin projectors. Each is unitary, also across the thermal seam. Thus \(\|H\|\le h=4\). At \(m>0\), \(D_m\) is invertible. For \(\operatorname{Re}A=(A+A^*)/2\) the following is a sum of positive operators:
\[
 (c+h)\operatorname{Re}D_m-D_m^*D_m
   =(h^2I-H^*H)+(c-h)(hI+\operatorname{Re}H)\ge0 .
\]
Conjugation by \(D_m^{-1}\) gives \(\operatorname{Re}D_m^{-1}\ge lI\), \(l=(m+8)^{-1}\). In particular
\(
 [z_y]p_U(z)/p_U(0)=\operatorname{Re}\operatorname{tr}(P_y D_m^{-1})/2\ge6l.
\)
The orientation gives \(p_U(0)>0\): its square is the real determinant, nonzero along the entire positive mass ray, and its leading coefficient at large mass is one. For real site masses the determinant is real by \(\gamma_5\)-Hermiticity. The Pfaffian polynomial has real coefficients since it and its coefficientwise conjugate have the same square and the same positive leading mass orientation (equivalently fix its nonzero constant at positive mass). The orientation and previous [physical partition lower bound (7)](../stage45_curved_20261124/mass/wilson_mass_normalization.md) retain the nonzero integrated denominator also at \(m=0\).

### Contact coefficients in all degrees

Set \(F(z)=p_U(z)/p_U(0)\), \(B=D_m^{-1}-lI\). Define the polynomial
\[
 q(s)=\prod_y(1-ls_y)^6 F\!\left(\left(\frac{s_y}{1-ls_y}\right)_y\right).
\]
The individual degree bound makes the displayed expression polynomial. We have \(q(0)=1\). Squaring, using \(F(z)^2=\det(I+D_m^{-1}S(z))\), and multiplying inside the determinant on the right by \(I-lS(s)\), gives the polynomial identity \(q(s)^2=\det(I+B S(s))\). If every \(\operatorname{Re}s_y>0\), then \(\operatorname{Re}(B+S(s)^{-1})>0\), so \(q(s)\ne0\). Its reality and its value at zero make it positive on the positive orthant.

For completeness, a real polynomial with these two half-plane and sign properties has nonnegative coefficients. Write \(p\) for the polynomial and fix all variables but one in the open right half-plane. The slice is either constant and nonzero or its roots \(r\) are in the closed left half-plane. In the latter case \(\operatorname{Re}(\partial_jp/p)=\sum_r\operatorname{Re}(z_j-r)^{-1}>0\) there. Thus \(p/n+\partial_jp\) is nonvanishing on the open polyhalf-plane for every positive integer \(n\). Its limit \(\partial_jp\) is either identically zero or nonvanishing there: if the limit had a zero and were nonzero somewhere, restrict to the complex line joining the two points and apply the one-variable Hurwitz theorem on the connected intersection with the polyhalf-plane. On the positive real orthant the real derivative is nonnegative by the same logarithmic derivative formula. Hence all successive nonzero partial derivatives obey the same two properties. Taking their limits at the origin proves the assertion.

Undoing the substitution therefore gives a coefficientwise comparison:
\[
 F(z)=\sum_j [s^j]q(s)\;z^j\prod_y(1+l z_y)^{6-j_y}
     \succeq \prod_y(1+l z_y)^6 .
\]
Multiply by the positive original \(p_U(0)\) and integrate. At \(m=0\) first pass to the limit in the **unnormalized** finite polynomial coefficient inequality at each gauge field. All coefficients and the lower factor are continuous in mass, including on the zero-Pfaffian stratum. Integrate at \(m=0\) and divide only by \(Z_0(0)>0\). This preserves the saturated minors on singular backgrounds. The comparison allows arbitrary compact gauge configurations in their original integral. It establishes scalar source coefficients and leaves the other physical source channels in the original law.

### Consequence in the prescribed order of limits

Fix a nonnegative smooth compact test \(j\) of positive integral supported inside a fixed physical period. With the project's physical scalar source \(z_y=a t j(ay)\), define \(J_a=a^4\sum_y j(ay)\). The bare linear response satisfies
\[
 \frac{6}{m+8}a^{-3}J_a
  \le [t]\frac{Z_m(atj)}{Z_m(0)}
  \le \frac{6}{1+m}a^{-3}J_a.                           \tag{2}
\]
This proves the power in the previous local-mass **upper** estimate (22) is attained in order for bounded nonnegative bare masses. In particular the one fixed test already diverges on sending the spacing to zero at fixed period. Dividing by a source-independent vacuum scalar cancels from the ratio and cannot remove this derivative. For nonnegative source amplitudes, (1) also bounds the entire scalar polynomial between the products \(\prod_y(1+l a t j(ay))^6\) and \(\prod_y(1+a t j(ay)/(1+m))^6\) for \(t\ge0\). For each fixed positive integer \(d\) its coefficient of \(t^d\) is of order \(a^{-3d}\): select distinct sites in a fixed open sub-box where \(j\) has a strictly positive lower bound for the lower estimate, and use \(\binom{6|\operatorname{supp}_a j|}{d}\) and \(\|j\|_\infty\) for the upper estimate. All exact multiple occupancies remain in (1).

An identity subtraction for the scalar composite can change (2). A same-history bound for its subtracted source and higher connected contact terms remains necessary for D10. A Ward root with a negative bare mass is possible. The fieldwise inequality used here fails there: take unit spatial links and a temporal holonomy with fundamental eigenvalues \(i,-i\). The adjoint holonomy cancels the antiperiodic seam on two colors. On their covariantly constant modes \(D_m=mI\), so the inverse real-part inequality fails for \(m<0\). On the single-site thermal lattice all spatial shifts are the identity, and the third color has temporal shift \(-1\). The exact oriented polynomial is \(m^4(m+2)^2\). Its one-site logarithmic derivative \(4/m+2/(m+2)\) is negative for \(-1<m<0\). This example concerns the fieldwise method. A negative-mass estimate for the fully integrated signed law requires a separate argument. Neither a source-specific upper bound nor this bare divergence establishes the interacting D10 criterion.

### Independent rational check of the mixed coefficients

Use one spatial site with identity spatial links and two temporal sites with site shifts \(s,t\). The temporal forward and backward spin blocks each have two spin components. For an adjoint temporal-holonomy eigenvalue \(u=\pm1\), the AP shift gives the two-site determinant \(w+u\), \(w=(1+m+s)(1+m+t)\). Squaring the oriented Pfaffian gives the full Dirac determinant, and its leading mass coefficient fixes the square-root sign. Thus the original Pfaffian is \((w-1)^p(w+1)^{6-p}\), with \(p=0\) for unit holonomy and \(p=4\) for fundamental holonomy \(\mathrm{diag}(i,-i)\). The following calculation was run with CPython's exact rational arithmetic.

~~~sh
python3 -I -B - <<'PY'
from fractions import Fraction as Q
from itertools import product
from math import comb

checked = 0
for m, p in product((Q(1, 2592), Q(1, 5), Q(1), Q(8)), (0, 4)):
    x, lower = 1 + m, 1 / (m + 8)
    poly = [
        sum(comb(p, i) * (-1)**(p-i) * comb(6-p, k-i)
            for i in range(p+1) if 0 <= k-i <= 6-p)
        for k in range(7)
    ]
    vacuum = sum(coef * x**(2*k) for k, coef in enumerate(poly))
    for i, j in product(range(7), repeat=2):
        numerator = sum(poly[k] * comb(k, i) * comb(k, j) * x**(2*k-i-j)
                        for k in range(max(i, j), 7))
        assert numerator >= vacuum * comb(6, i) * comb(6, j) * lower**(i+j)
        checked += 1
print(f"{checked} AP mixed mass coefficients passed")
PY
~~~

Output: **392 AP mixed mass coefficients passed**. This check covers both local saturations and all mixed orders for these two backgrounds. The all-background result uses the analytic half-plane argument above. For comparison, earlier PR #268 already bounded the signed one-point function from below on its sufficiently stiff cubic sequence; the [whole-window integrated pressure argument](signed_pressure.md) deals with either mass sign and arbitrary positive coupling under its stated size assumptions.
