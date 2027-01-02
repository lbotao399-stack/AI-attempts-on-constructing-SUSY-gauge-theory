# One small positive mass in the sea and in all the sources

OpenAI Codex, 2027-01-01. D01.2. Use [common](common.md),
[occupied](occupied.md), [variation](variation.md) and
[the massive source calculation §§1–3](../../research/mass_gap_d01_vanishing_sea_mass_20261229/source.md).
Here a source line is a pair of coordinates related by
the spin antiunitary. There are 16 such lines per site.

## 1. Sequence

Keep the chosen zero-mass reference, the coefficients
$\beta_{\rm bare}$ and $a$ on the *identical* lattices
of common §1, the unmarked auxiliary kernels and the
specified physical scales and origins. In one constant
part of the increasing order sequence fix the preceding
levels, including the ramp, and a level $s$ beyond
it and above all levels to be observed at this stage.
Use arbitrary large recurring candidates $N$ on this
plateau of index $J$, ratio $L$, with one extra step
of constant data available at the bare end. Here $N$
counts steps of the increasing order sequence. At
fixed period $d=3^i$ and fixed plateau,
\[
 a=a_s L^{s-N},\qquad y_N=y_s+{33\over4\pi^2}(N-s)\log L,\qquad
 u=\lceil N^\theta\rceil,\quad \rho=L^{-\lceil\sqrt u\rceil},
 \qquad D_m=D+m(1-D),\quad m=a z .                                 \tag{1}
\]
The exponent $0<\theta<1$ is chosen from the comparison
of the two columns below. Use the estimates up to
$z=\rho$ and take this last value for the physical
family, common to all sides. In particular $m>0$ is
in the original allowed range. The gauge action,
orientation, all AP seams and trivial center remain
as before. Write $P_N$ for changing fixed polynomials
in $1+N$, $E_N$ for bounds $\le C_\epsilon
\exp(C_\epsilon N^\epsilon)$ for every $\epsilon>0$.
Constants can depend on the fixed data of this stage.
For all fixed $b,c>0$ and finite $k$,
\[
  E_N\rho^b,\qquad E_N\rho^{-k}L^{-cu},
                    \qquad E_N\rho^{-k}a^b                          \tag{2}
\]
are smaller than every inverse power, by taking
$\epsilon<\theta/2$. The second and third statements
do not follow just from rapid decay of the last factor.

## 2. Exact lines

Use $d\mu$ for the original gauge weight and the
probability kernels of the common history. Write
$p_m=\operatorname{Pf}(CD_m)$ and
$[Y]_m=\int Y\,d\mu/\int p_m\,d\mu$, so
$\mathbb E_m Y=[p_m Y]_m$. Positivity and the
original source orientation are finite §§3–5.
With $C=-J_{\rm spin}\Gamma$ the unscaled centered
source is $\Phi(U_m\Psi_P;\eta)$ where
\[
 U_m=\prod_\ell(1+m\sigma_\ell X_{\ell 1}X_{\ell 2}).
\]
For physical sources scale every centered slot by
$\sqrt{1-m}$ and restore the **unscaled** self
contact $e^{\eta^t C^{-1}\eta/2}$ by occupied (2).
Use charged §1 when the output is kept unscaled.
The factors commute. Expansion on labelled subsets
restores all saturations, including the minors with
six, twelve and higher compulsory slots on the
untwisted background, and accidental zero modes.
No different valence mass is used.

Let $E_c$ be the full spectral projection of $|D|$
at $c$. Use the physical height $d_c/a$ with
$d_c^2=c^2+m^2(1-c^2)$. It is strictly increasing
as a function of $c\in[0,1]$ for $m<1$ and
\[
 \begin{split}
 p_m&=m^{\dim\ker D/2}\prod_{0<c<1}
                          (d_c^2)^{\operatorname{rank} E_c/4},\\
 K_m&=(1-D)D_m^{-1},\qquad D_m^{-1}=1+(1-m)K_m,\\
 |K_m| E_c&={\sqrt{1-c^2}\over d_c} E_c,\qquad
                 \Re K_m=m K_m K_m^* .                            \tag{3}
 \end{split}
\]
Indeed $D$ is normal with $\Re D=D^*D$ and both
members of a conjugate pair are included. Apply
the positive square root of the determinant by
continuation from one. The last relation uses the
anti-Hermitian $(1-D)D^*$. These inverse formulas
are for $m>0$. In particular the unscaled two-slot
coefficient $W_m(x,h)$ is $p_m xK_m C^{-1}h^t$.
For $x$ of chirality $\sigma$ and
$x'=\bar x J_{\rm spin}$ we obtain
\[
 \begin{split}
 P_m(x)&=\sigma W_m(x,x')=m p_m\|xK_m\|^2,\\
 \sum_c|xE_c K_m C^{-1}h^t|&\le\|xK_m\|\,\|h\|,\qquad
 \mathbb E_m\sum_c|xE_c K_m C^{-1}h^t|
                   \le\sup\|h\|\sqrt{[P_m(x)]_m/m}.               \tag{4}
 \end{split}
\]
In fact $C^{-1}(x')^t=\sigma x^*$ and
$K_m^*=\Gamma K_m\Gamma$. The two projections of
a single line agree by $CE_c=E_c^t C$, so only equal
heights survive. Use orthogonality at both ends,
then Cauchy–Schwarz in the positive probability.
For the marked unit contact drop $K_m$ in the first
inequality. The rules include the entire kernel
at $d_0=m$ and arbitrary merging of the heights,
also with the original $c/a$ cuts.

## 3. Output at fixed level

Use all slots of the unscaled $B_{s,N}$ of common.
Let $T^m_{I,s}$ be the centered output vector with
specified initial slots $I$. Put $T^m_s=T^m_{\emptyset,s}$
and use the same linear functional $\xi_s$ of
variation §1. With $A$ a set of compulsory chiral
lines let
\[
 P_{m,s}(A)=\sum_S m^{|S|}\sum_{D'} P(A\cup S\cup D'),
\]
where $S$ ranges over microscopic line subsets and
$D'$ over the $16V_s$ output line subsets. These
are unions of *labelled* entries. Coinciding rows
give the actual exterior coefficient. On every draw
\[
 p_m\le\|T^m_s\|\le P_{m,s}(\varnothing)
       =\langle\xi_s,T^m_s\rangle,\qquad
 \|T^m_{I,s}\|\le\sum_{A\subset I}
       \sqrt{P_{m,s}(A)P_{m,s}(I\setminus A)} .                    \tag{5}
\]
To prove this take independent strengths in
variation (1) on appended $S$, extracting the
square on each. Both slots are required on the
left and the complete pair is required on both
factors on the right. Now extract each strength
in $I$ once and set all output strengths to one.
Keep any one required choice of slots on the
left. Take the triangle inequality over $S$
and use Cauchy–Schwarz with weights $m^{|S|}$
on each split. The empty case has the same
proof, with lower bound from the empty coordinate.
Consequently variation (2) still holds with
these positive readings, including event weights.

For an additional paired output direction $e,e'$
the two single squared norms at fixed $S$ are
equal by the antiunitary. Their sum is twice
the product of the empty and complete readings
by the coefficient of the first power of its
strength. Hence for the output variable $\zeta$,
\[
 \|(e\zeta)T^m_s\|^2\le P_{m,s}(\varnothing)
   \langle\xi_s,\sigma(e\zeta)(e'\zeta)T^m_s\rangle .              \tag{6}
\]
Here apply the same identity with the extra
slot in the output exterior multiplication:
its complementary projection retains the
unoccupied $e$ coordinate. For a unit $e$
rotate to the first pair, and give that
output pair strength zero while extracting
its separate empty, single and complete
readings. If the empty and complete sums on
the remaining slots are $A,B$, the squared
norm on the left for fixed $S$ is
$A^2+AB=(A+B)A$, and the second factor on
the right is $A$. Use homogeneity and the
same weighted inequality. Scaling the output
slots physically only decreases the left norm.
In particular $d\nu_m=P_{m,s}(\emptyset)d\mu/
\int p_m\,d\mu$ is a positive **linear** reading
dominating the variation. Equality of the norm
and the complete-line sum is not used at $m>0$.
