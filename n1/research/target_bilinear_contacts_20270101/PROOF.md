# A local mass sum at the original cutoff

Write $V$ for the number of coarse sites and $k=6V$. Brackets in this note denote `read`, with the opposite seams, fixed coupling, same cutoff and original massless vacuum of the lattice correlation. Let $a>0$ be the spacing. All coefficients are Taylor coefficients, including the factorial convention.

## 1. Accounting for odd mass

Let $P$ be the centered polynomial of $D+z(1-D)$ and $F$ the additive polynomial of $D+xI$, in the conventions of [the mass packet](../target_mass_coefficients_20270101). The scalar factors and vacuum normalization are identical. For $r\le k$,

$$
[x^r]F=\sum_{j=0}^r {k-j\choose r-j}[z^j]P.
$$

This is the homogeneous Pfaffian substitution $(1+x)^kP(x/(1+x))$. [Point](TargetBilinearContacts/Point.lean) works before field integration. [Triangle](TargetBilinearContacts/Triangle.lean) integrates the finite sum using the coefficient integrability statements. There is no inverse of a field-dependent massless operator.

Write $b=[z]P$, $Q=[z^2]P$, $T=[x^2]\exp(-kx)F(x)$. The scalar vacuum coefficient is one. The linear additive coefficient is $k+b$ and the quadratic one is $\binom{k}{2}+(k-1)b+Q$. Thus

$$
T=Q-3V-b,\qquad R=\sqrt{1+2|Q|}+|b|.
$$

The complex coefficients $Q,b$ are nonnegative by the mass packet. Consequently $|Q|=\Re T+3V+|b|$. For example $R\le B$ is equivalent to $|b|\le B$ and $1+2(\Re T+3V+|b|)\le(B-|b|)^2$. The older formula omitting $b$ holds exactly when $b=0$. The selected index guard remains a sufficient way to obtain this extra equality. See [Correction](TargetBilinearContacts/Correction.lean), [Signed](TargetBilinearContacts/Signed.lean) and [Undivided](TargetBilinearContacts/Undivided.lean).

## 2. Constant readings using compact tests

Let $Z$ be the original block matrix. A recovering row satisfies $\sum_u r_u Z_{uv}=1$ for each of the two bilinear labels $v$. Its scaled cost is $S=a^{-4}\sum_u|r_u|$. The row can depend on the cutoff. The two one-slot and four two-slot constant readings $L_u,W_{uv}$ then satisfy

$$
a^4 b=\tfrac12\sum_u r_u L_u,\qquad
a^8 T=\tfrac18\sum_{u,v}r_u r_v W_{uv}.
$$

[Single](TargetBilinearContacts/Single.lean) uses the first-order shifted mass and [the previous two-slot identity](../target_centered_susceptibility_20270101). These are complex bilinear, ordered products, without conjugation of the second row.

To read a constant on a torus of fixed period $d>0$, take a nonnegative smooth bump equal to one on the ball of radius $2d$ and supported in the closed ball of radius $3d$. Divide by its sum over the $d$-period lattice. Coordinatewise integer parts give a translate in the inner ball. Local finiteness makes the denominator smooth. The even and odd wraps of the resulting compact Schwartz test add to one, as shown in [Unity](TargetBilinearContacts/Unity.lean). This suffices for the even bilinears. A single slot is separated automatically. There is no such argument for the whole two-slot constant test.

## 3. The complementary pairs are ordinary separated words

Fix $h>0$. Multiply the preceding test by the translates of the analogous unit test at spacing $h$. Only finitely many translates meet the first compact support. Periodizing the resulting patches gives nonnegative pieces $f_i$ summing to one. Every point in the support of a patch lies within $3h$ of its centre, also after a period translation. [Torus](TargetBilinearContacts/Torus.lean), [Near](TargetBilinearContacts/Near.lean) and [Pairs](TargetBilinearContacts/Pairs.lean) prove the support and sum assertions with integer period shifts.

Keep the ordered pairs of centres at periodic distance strictly less than $7h$, and set $g(x,y)=\sum_{\rm kept} f_i(x) f_j(y)$. Then $0\le g\le1$. A nonzero omitted product forces periodic distance at least $h$. A nonzero retained product forces distance strictly less than $13h$. In particular $g(x,x)=1$, including across the seam. No restriction on $h/d$ is needed.

Let $W^g$ be the two-slot lattice correlation with this mask. [TwoWords](TargetBilinearContacts/TwoWords.lean) realizes each omitted patch product by an actual separated word. [Outer](TargetBilinearContacts/Outer.lean) sums the finite roster. At fixed period and width, raw-array boundedness supplies a common finite $C\ge0$ with $|L_u|,|W_{uv}-W^g_{uv}|\le C$ eventually. No moving tests enter this use of boundedness.

## 4. The local sum and the cutoff quantifiers

Put $M_x=\mathrm{localRawMass}(x)-12\,1$. The literal reading is

$$
T_g=\tfrac18\sum_{x,y}g(\mathrm{position}(a,x),\mathrm{position}(a,y))[M_x M_y].
$$

The product is taken **inside one reading**. It includes equal sites. [Physical](TargetBilinearContacts/Physical.lean) recovers $M_x$ at a site and [Literal](TargetBilinearContacts/Literal.lean) proves $a^8 T_g=\tfrac18\sum_{u,v} r_u r_v W^g_{uv}$. Thus no powers of $a$ are implicit in $T_g$ besides the positions. In particular the result is independent of a choice among recovering rows. Taking absolute values only on the bounded pieces gives

$$
|b|\le CS/2,\qquad
\left|\,|Q|-3V-\Re T_g\,\right|\le C(S^2/8+S/2).
$$

In [Fixed](TargetBilinearContacts/Fixed.lean), $C$ and the eventual cutoff precede the choice of $r$. In [Array](TargetBilinearContacts/Array.lean), the existing bare presentation is applied to the very same `OneArray` and its boundedness hypothesis. No product estimate at coincident supports is requested. For every $B\ge\max(1,S,\sqrt V)$ the last error is at most $5CB^2/8$. Elementary squaring in [Equivalent](TargetBilinearContacts/Equivalent.lean) yields

$$
\Re T_g\le B^2\Longrightarrow R\le(3+C)B,\qquad
R\le B\Longrightarrow|\Re T_g|\le(3+C)B^2.
$$

Finally [local_panel](TargetBilinearContacts/Final.lean) uses the first implication in the [forward response estimate](../target_ward_response_20270101). For each nonzero weight the strength site must be at lattice distance strictly greater than $1+2m$ from the response site. The sum of the weight norms times `total β 0 B` must grow at most polynomially in $m\to\infty$. Multiplication by $3+C$ preserves that condition. The remaining exponential decay controls every fixed power of $m$.

These results neither estimate $T_g$ at the interacting parameters nor extract $C$ uniformly over periods or widths. Any application to the original construction must obtain all such inputs on the same cutoff history, independently of the subsequent energy selection and the limiting field theory.
