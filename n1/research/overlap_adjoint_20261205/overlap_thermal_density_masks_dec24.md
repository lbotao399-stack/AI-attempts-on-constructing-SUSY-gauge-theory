# Resolvent bounds on field-selected sites and links

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [the thermal law and masses](overlap_thermal_density_target_dec24.md)
at **6b3bdaedc09a06827f33189e2ef3db3a78ac1865**.
All earlier results use its input main. In this calculation use
the notation of [vertical trace §1](overlap_vertical_trace_dec19.md),
$A=\Gamma D_m$, $G_t=(A-\mathrm i t)^{-1}$,
$F_m(t)=\operatorname{Tr}\log(A^2+t^2)/4$. The subscript
$\mathrm f$ denotes free operators with the same thermal signs
and mass. For a nonnegative site weight $0\le J\le1$, write
$|J|=\sum_{x\ {\rm sites}}J(x)$ and use spin and color identity
in the corresponding multiplication. Write $W_J(t)$ for the
free-subtracted reading [local quadratic §1](overlap_local_quadratic_dec19.md)
with weight $J$.

## 1. Statements

Use the translated rectangle event $\mathcal E$ of
[translated tails (3)–(4)](overlap_path_law_dec20.md) at the
original $s=\ell^{33}\beta^{-3/2}$. For any fixed $B>0$ one
can require $\mathbb P_{\rm g}(\mathcal E^c)\le e^{-BVs}$
by the pure estimate there. Write $q=\ell^2/\sqrt\beta$.
On this one event, uniformly for $0\le m\le1$,
$\beta^{-1}\le t\le1$,
$$
 \boxed{\displaystyle
  \operatorname{Tr} J\,\frac{t^4}{(A^2+t^2)^2}
                  \le C_B\ell\left(t^4 |J|+V q^4\right).}           \tag{1}
$$
For any tangent vector to all links write $v$ for the maximum
norm of the velocities in the original unit quaternion metric.
For $q\le t\le1$,
$$
 \boxed{\displaystyle
            |\dot F_m(t)|\le C_B V v q\sqrt\ell .}                  \tag{2}
$$
Both $J$ and the tangent vector can be chosen after observing
the field. The additive term of (1) is paid once for a union.

For $0<t\le1/(3\sqrt2)$ set
$$
 \widehat W_J(t)=2W_J(t)-W_J(\sqrt2\,t).
$$
Then the following consequence of (1) holds on the same event,
$$
 \boxed{\displaystyle
 |\widehat W_J(3t)-\widehat W_J(t)|
                 \le C_B\ell\left(t^4 |J|+V q^4\right).}            \tag{3}
$$
For a real eigenvalue $x$ the derivative in $\log t$ of the
unsubtracted scalar expression is
$$
  t\,\partial_t\frac{2\log(x^2+t^2)-\log(x^2+2t^2)}4
      =\frac{t^4}{(x^2+t^2)(x^2+2t^2)}.
$$
For heights below $\beta^{-1}$ use monotonicity of
$t^4/(x^2+t^2)^2$ to bound the trace by (1) at $\beta^{-1}$.
The term $\beta^{-4}|J|$ is bounded by $Vq^4$, for the free
operator as well.
Integrate in $\log t$ against the positive spectral weights of
$J$, then subtract the free reading. At heights at least $\beta^{-1}$ the free
term uses just the first cost in (1) by the free grid bound below. There is
no assumption that $J$ commutes with $A$.

## 2. Rectangular comparison

Use [the exact color rows (1)](overlap_path_rows_dec20.md)
on $\mathcal E$, extended by spin identity. Write $F$ for this
multiplication from the free copies to physical spinors.
Thus $F F^\dagger=1$. For the adjoint transport $O(x,y)$
from a neighbor $y$ to $x$, the fourth mean of the block
Hilbert–Schmidt norms of $O(x,y)F(y)-F(x)$ is at most
$$
 C_B\left(\ell\sqrt{\ell/\beta}
                   +\ell^2(s/\beta)^{1/4}\right)\le C'_B q.
$$
The time seam is on the hop in both spaces. Denote full
Schatten norms by subscripts, with $\|\cdot\|$ the operator
norm. Let $H_{\mathrm f}$ act on all copies, and take the
rectangular difference $H F-FH_{\mathrm f}$. This is a sum
of eight multiplications by the errors just bounded times
fixed spin matrices and free shifts by one. By the count in
[thermal mass response §2](../joint65_20261211/thermal_mass_response_dec12.md),
the site diagonals of $|G_{t,\mathrm f}|^2$ and
$|G_{t,\mathrm f}|^4$ are bounded by $C$ and $C\ell$
times identity respectively. Indeed the inverse is normal
and has modulus scalar at each momentum, bounded by
$C/(|p|+t)$. Summing shells down to $t$ gives the claim.

For any rectangular multiplication $M$ and free shift $S$,
$$
 \begin{aligned}
 \|M S G_{t,\mathrm f}\|_2^2
   &\le C\sum_{x\ {\rm sites}}\|M(x)\|_{\rm HS}^2,\\
 \|M S G_{t,\mathrm f}\|_4^4
   &\le C\ell\sum_{x\ {\rm sites}}\|M(x)\|_{\rm HS}^4 .
 \end{aligned}                                                       \tag{4}
$$
For the second use trace Cauchy–Schwarz
$\operatorname{Tr}(XY)^2\le\operatorname{Tr}X^2Y^2$ for
$X=M^\dagger M$, $Y=|G_{t,\mathrm f}|^2$, moving $S$ through
the free modulus. The same inequalities hold with a uniformly
bounded free spin multiplier before $G_{t,\mathrm f}$, by
the scalar modulus. No trace over unused copies occurs.

Both Wilson operators have spectra in
$1/\sqrt2\le |x|\le7$. Use the two fixed contours in
[overlap pressure §2](../joint65_20261211/overlap_pressure_integral_dec12.md)
and write $R_\zeta=(\zeta-H)^{-1}$ for the Wilson inverse,
with the same convention on free copies. Then
$$
 R_\zeta F-F R_{\zeta,\mathrm f}
     =R_\zeta(HF-FH_{\mathrm f})R_{\zeta,\mathrm f}.
$$
The right free factor is a bounded spin multiplier.
Integrating on the contours with the original coefficient
$(1-m)/2$ proves for $E=AF-F A_{\mathrm f}$,
$$
 \|E G_{t,\mathrm f}\|_2\le C_B\sqrt V q,\qquad
              \|E G_{t,\mathrm f}\|_4\le C_B(V\ell)^{1/4} q.        \tag{5}
$$
The same bounds hold with $R_\zeta F-F R_{\zeta,\mathrm f}$
in place of $E$, also with the last free inverse omitted.

## 3. Two iterations before taking a trace

Set $T=tG_t$, $T_{\mathrm f}=tG_{t,\mathrm f}$,
$L=E G_{t,\mathrm f}$. Both scaled inverses are contractions.
Resolvent multiplication and $FF^\dagger=1$ give
$$
 \begin{aligned}
 T F&=F T_{\mathrm f}-T L,\\
 T^2 F&=F T_{\mathrm f}^2-T L T_{\mathrm f}-T^2 L.
 \end{aligned}                                                       \tag{6}
$$
By (4) and the free fourth diagonal bound,
$$
 \|J^{1/2}F T_{\mathrm f}\|_4\le C t(\ell |J|)^{1/4},\qquad
 \|J^{1/2}F T_{\mathrm f}^2\|_2\le C t^2(\ell |J|)^{1/2}.
$$
In the last line of (6) we need $\|J^{1/2}T\|_4$
and $\|J^{1/2}T^2\|_4$. The latter is at most the former,
and the first line gives
$$
 \|J^{1/2}T\|_4=\|J^{1/2}TF\|_4
       \le C t(\ell |J|)^{1/4}+C_B (V\ell)^{1/4}q .
$$
By Hölder at four
and four in the last line of (6),
$$
 \|J^{1/2}T^2\|_2=\|J^{1/2}T^2F\|_2
        \le C_B\sqrt\ell\left(t^2 |J|^{1/2}+\sqrt V q^2\right)
$$
using $2ab\le a^2+b^2$. Squaring proves (1). In particular
$\|G_t\|_4\le C_B(V\ell)^{1/4}$ for $t\ge q$.
The argument is unchanged at opposite height.

## 4. A trace with a single varied hopping matrix

By cyclic differentiation
$\dot F_m(t)=\operatorname{Re}\operatorname{Tr}(G_t\dot A)/2$.
Here $\|\dot H\|\le C v$ and $\|\dot A\|\le C v$ by the
fixed contours and both hop orientations.
The rectangular identity
$$
 G_t-FG_{t,\mathrm f}F^\dagger=-G_t L F^\dagger
$$
and (5) cost at most $C_B\sqrt{V\ell}\,q$ in Hilbert–Schmidt
norm for $t\ge q$. Thus replacing $G_t$ costs at most
$C_B Vv q\sqrt\ell$ in the trace. In each Riesz integrand
move the remaining factors to read
$$
 \operatorname{Tr}\dot H R_\zeta F G_{t,\mathrm f}F^\dagger R_\zeta .
$$
Replace the two rectangular Wilson factors by
$F R_{\zeta,\mathrm f}$ and $R_{\zeta,\mathrm f}F^\dagger$,
respectively. Each error next to the free inverse costs
$C_B\sqrt V q$ in Hilbert–Schmidt norm by §2, taking the
adjoint at conjugate contour and opposite height for the
right factor. The other Wilson factor is bounded and
$\|\dot H\|_2\le C\sqrt V v$.

The remaining free product between $F$ and $F^\dagger$ is a
spin kernel times copy identity. Each nearest-neighbor block
has norm at most $C$ by Cauchy–Schwarz on the thermal grid
and the free second moment. A hop from $y$ to $x$ has
$\dot O(x,y)=Z O(x,y)$ with $Z$ skew real and $\|Z\|\le C v$,
including the reverse hop in its own axes. Its color trace is
$$
 \operatorname{tr}Z O(x,y)F(y)F(x)^\dagger
       =\operatorname{tr}Z\big(O(x,y)F(y)-F(x)\big)F(x)^\dagger .
$$
Indeed $\operatorname{tr}Z=0$. Any seam contributes just the
common spin sign. Summing the block errors in first mean
costs $C_B Vv q$ by §2. This proves (2). The rows $F$
were used at the point of evaluation only. No derivative
of their construction is required.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
