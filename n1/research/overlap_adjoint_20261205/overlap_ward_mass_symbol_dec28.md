# Strict positivity and a rational enclosure of the gamma-trace mass contact integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2, E12.2, E15.2, E16.2 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **44a194c3dfda82840e7c292453ee74150a4e52f6**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the original kinetic and link vertices. The first weak coefficient below is the ordinary infinite-grid integral. Its identification with a complete physical contact requires an additional estimate on the renormalized operator.

* [Rows](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Super](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Bare](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Near](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [Modulus](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [CubicIntegral](overlap_ward_cubic_integral_dec28.md)
  **0254d55041ea7663f5e8bf554e9ab6817aecad8d**.

Use the source, color, momentum and extraction order in the following comparison from PR #1070. The calculations here derive the scalar expression directly from the first vertex and its incoming derivative.

* [ordinary symbol](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E07-2-gamma-trace-E2-equation-mass-first-weak-master-positive-dec27.md)
  **41f3d823520157b4b661497d2aafa1c112d309d5**.
* [ordinary sign audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E07-2-gamma-trace-E2-equation-mass-ordinary-independent-npcoef-dec27.md)
  **6523211e536725aea1deb6caf3b7f075ae701b81**.
* [mass calibration](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E07-2-gamma-trace-E2-mass-actual-complete-read-bridge-dec27.md)
  **86b08e936bebc81763b7309df187f9d508f540e8**.

* [symbol and positivity](check_overlap_ward_mass_symbol_dec28.py)
  **093e3cddfd606fbd0c51906b547ca30fbe5f8132**,
* [rational integral](check_overlap_ward_mass_integral_dec28.py)
  **2436fc3f41bacd0079c75c60c986f32a2f095683**.

## 1. Which mass coefficient

Write $a_N$ for the lattice spacing, $Z_N$ for the
current multiplier, $h_N,t_N$ for the slot and link
units, $g$ for the bare coupling and
$d_N=g\sqrt{a_N}Z_N/(h_Nt_N)$ as in the ordinary
symbol. Use one equation variable $\xi$ on the
positive gamma trace of $Y=F/g$, with $F$ the
symmetric clover, multiplied by $a_N^{3/2}$ and
the source test. In Super (9) use plus output
and charge $-1$. All linear terms have only a
minus slot. For the shift $u=C^{-1}F_{\rm meas}^T\xi$
of Near (6), $F_{\rm meas}$ the indicated measured
row and $C$ the charge matrix, the two internal
terms on the quadratic factor add by skewness of
$C\mathcal X_\nu D$. Here $D$ is the half-overlap
and $\mathcal X_\nu$ the two link placements of
Bare (2). In field order their sum on that factor
is $2X^TC(\mathcal X_\nu D)u$ for centered spin
$X$. Use the left extraction of the ordinary symbol,
keeping the field-to-source phase. The prefactor is
$$
       \frac{a_N^{3/2} Z_N g^2}{2h_Nt_N}
                          =\frac{a_Nd_N g}{2}.
$$
After this factor the first positive degree in
the gauge expansion is $g I_{\rm mass}$ in the
minus mass coordinate $X_-^T C_- X_-/2$ with the
invariant color metric. We prove
$$
   \boxed{\displaystyle
        \frac{357016}{10^6}\le I_{\rm mass}\le
                                \frac{363305}{10^6}.}              \tag{1}
$$
The mass here refers to a **local field** at the
collision. It is a different quantity from an
excitation energy.

## 2. Overlap vertices

Use the ordinary symbol's four-vector $k$ on
$[-\pi,\pi]^4$, $s_i=\sin k_i$, $a_i=1-\cos k_i$,
and its elementary symmetric polynomials
$A,B,C_3,C_4$ in $a_i$ of degrees $1,2,3,4$.
Write $m=A-1$ for the Wilson scalar,
$E^2=m^2+|s|^2=1+2B$ with $E>0$, and $X=2A$
for the Wilson gauge denominator in this calculation.
Use the Euclidean Clifford matrices $\gamma_j$ with
upper right block $-\mathrm i$ times the Pauli
matrix on spatial directions, identity on direction
four, and adjoint lower left blocks. Let $\Gamma$
be $+1,-1$ on the two blocks. Use
$\varepsilon_{12}=-\varepsilon_{21}=1$ and zero
diagonal, $C=\operatorname{diag}(-\varepsilon,\varepsilon)$.
Thus
$$
 \begin{aligned}
 H(k)&=\Gamma(m+\mathrm i\gamma\cdot s),&
 D_0(k)&=\tfrac12(1+\Gamma H(k)/E),\\
 H_\mu(k)&=\mathrm i\cos(k_\mu/2)
            (\gamma\cdot s\,\gamma_\mu-s_\mu 1)\big|_{++},&
 D_0(-k)^{-1}&=1+\frac{\mathrm i\gamma\cdot s}{E+m}.
 \end{aligned}                                                     \tag{2}
$$
$H_\mu$ is the linearized positive clover, with the
same midpoint link variables as in CubicIntegral §1.
Dot products in (2) use the Euclidean metric.
The inverse follows by multiplication using $E^2-m^2=|s|^2$.
It is only the free symbol at nonzero momentum.

For input $p$, output $p'$ write $D_1(p,p'-p,\mu)$
for the first link derivative with the real adjoint
generator removed. Between the two momenta the
corresponding derivative of $H$ is
$$
 H_1=\Gamma\left(\gamma_\mu\cos((p_\mu+p'_\mu)/2)
                      -\mathrm i\sin((p_\mu+p'_\mu)/2)\right).
$$
This follows by differentiating the forward and
backward Wilson links with opposite signs.
Resolving the two eigenspaces of $H$ gives
$$
 D_1(p,p'-p,\mu)=\frac{\Gamma}{2(E(p')+E(p))}
    \left(H_1-\frac{H(p')H_1 H(p)}{E(p')E(p)}\right).               \tag{3}
$$
Indeed equal signs have divided difference zero
and opposite signs give $2/(E(p')+E(p))$ on the sign
function. For the site sum the two tangent positions
give $2\cos((p'-p)_\mu/2)$ when the tangent carries
$p'-p$. At a constant tangent the commutator corrections
of the left and right variations cancel.

The derivative for a constant tangent on an incoming
line is $-\mathrm i\partial_{k_\nu}$. In the ordered
second derivative keep the outgoing momentum zero.
With $D_{2,\rm ord}$ denoting the base derivative
outside, tangent inside, and $D_{2,\rm seag}$ the
same-link second vertex as in the ordinary symbol,
$$
 \begin{aligned}
 D_1(k,0,\nu)&=-\mathrm i\partial_{k_\nu}D_0(k),\\
 2D_{2,\rm ord}(k,-k,0,\mu,\nu)
        +\delta_{\mu\nu}D_{2,\rm seag}(k,-k,0,\mu)
            &=-2\mathrm i\partial_{k_\nu}D_1(k,-k,\mu).
 \end{aligned}                                                     \tag{4}
$$
Here $\delta_{\mu\nu}$ is the Euclidean axis metric.
For the second line apply the incoming derivative
to the resolvent formula for the first vertex,
integrating around the two separate spectral parts.
Differentiating the incoming resolvent inserts
$-\mathrm i\partial_{k_\nu} H(k)$ between two copies
of that resolvent, giving the specified ordered
term. The outgoing resolvent is fixed. Differentiating
the midpoint inside $H_1$ gives
$$
    -2\mathrm i\partial_{k_\nu} H_1
    =\delta_{\mu\nu}\Gamma
       \big(-\cos(k_\mu/2)+\mathrm i\gamma_\mu\sin(k_\mu/2)\big).
$$
Thus the factor two in (4) includes precisely one
same-link insertion. No derivative in (4) acts on
the external clover.

## 3. Color, the Schur sign and the polynomial

Take the real adjoint generator $\mathrm{AD}_i$ to
be cross product by the $i$th color axis. For constant
external momenta the two color orders in the source
tadpole give
$$
 \sum_{\substack{j=1,2,3\\\mathrm{gauge\ colors}}}
  \mathrm{AD}_j\mathrm{AD}_i e_j=2e_i,\qquad
 \mathrm{AD}_i\mathrm{AD}_j e_j=0\quad\text{for each }j .
$$
Here $e_j$ is the color basis vector. In the exchange
with the spin action the two color sums for external
indices $i,l$ are
$$
 \begin{aligned}
 \sum_{\substack{k,j=1,2,3\\\mathrm{internal\ colors}}}
       (\mathrm{AD}_i)_{kj}(\mathrm{AD}_j)_{kl}&=-2\delta_{il},\\
 \sum_{\substack{k,j=1,2,3\\\mathrm{internal\ colors}}}
       (\mathrm{AD}_k)_{ij}(\mathrm{AD}_j)_{kl}&= 2\delta_{il}.
 \end{aligned}
$$
Use the invariant color metric for matrix entries.
These identities follow from the vector triple
product. The same-link color product takes the
average of the two orders. The exchange source
takes their antisymmetrization in its two spins.

For a spin matrix $D$ and clover entry $H$ use
the ordinary symbol's two-slot expression
$$
 T_\nu(D,H)=
   (\gamma_\nu|_{+-})^T\varepsilon
                   [(C D C^{-1})_{-+} H^T]^T .
$$
With the gauge direction $\mu$ fixed, let $U_{\rm tad}$
and $U_{\rm ex}$ be the ordered matrices before
subtracting their transposes. Equations (3)–(4) give
$$
 \begin{aligned}
 U_{\rm tad}
  &=-4\mathrm i\sum_{\substack{\nu=1,\ldots,4\\\mathrm{link\ directions}}}
          T_\nu(\partial_{k_\nu}D_1(k,-k,\mu),H_\mu),\\
 U_{\rm ex}
  &=4\sum_{\substack{\nu=1,\ldots,4\\\mathrm{link\ directions}}}
      \left[T_\nu(D_1(k,0,\nu),H_\mu)
       +\cos(k_\nu/2)T_\nu(D_1(k,-k,\nu),H_\mu)^T\right]\\
  &\hspace{35mm}{}\cdot
                 [D_0(-k)^{-1}D_1(0,-k,\mu)]_{--}.
 \end{aligned}                                                     \tag{5}
$$
The positive exponent gives the internal covariance
$-D_0(-k)^{-1} C^{-1}$ from external centered slot to
action slot. The minus cancels that of the first
exchange color sum. Equivalently expand the negative
off-diagonal product in the Schur complement in both
orders, the transposed order having the odd sign.
The generator trace and the repeated-color cubic
gauge contraction vanish. The contracted clover
second derivative vanishes because the two links
are in one color and the curvature is odd there.
A same-minus centered internal contraction at
degree zero vanishes since $D_0^{-1}-1$ is
off-diagonal. This exhausts first degree with
two open mass slots. Transversality of the clover
in (2) permits the gauge covariance $1/X$ times
the metric.

In the mass convention the scalar projection on
either $U$ is
$\operatorname{tr}(C_-^{-1}(U-U^T))/2=U_{12}-U_{21}$.
Summing the two projections over $\mu$ and dividing
by $X$, one obtains
$$
 I_{\rm mass}=\int
 \frac{Q_{\rm poly}}{E^2(E+1)^2 A(A+E-1)}
                        \,\frac{d^4k}{(2\pi)^4},                  \tag{6}
$$
where, grouped by degree in $E$,
$$
 \begin{aligned}
 [1]Q_{\rm poly}
 &=8A^3 B+2A^3 C_3-2A^2B^2-32A^2B-14A^2 C_3+4A^2 C_4\\
 &\quad-22AB^2+12AB C_3+12AB+18A C_3-4A C_4\\
 &\quad+96B^2-48B C_4+48B-24C_4,\\
 [E]Q_{\rm poly}
 &=-6A^3-11A^2B+12A^2+2AB^2+4AB-9A C_3
           +12A C_4\\
 &\quad+32B^2-12B C_3+48B-24C_4 .
 \end{aligned}                                                     \tag{7}
$$
Brackets here mean constant and linear coefficient,
respectively. To check the reduction clear
$X E^4(E+1)^2(E+m)$ in (5) with its gauge factor.
Use $\partial_{k_\nu}E=s_\nu(A-a_\nu)/E$ and
absorb the clover half cosine into the transition
vertex in its direction. Then its trigonometric
factors become $(1+\cos k_\mu)/2$ and $s_\mu/2$.
On differentiating, multiply by that half cosine
**after** taking the derivative. The exact Gaussian
rational calculation in `derive` has no odd sine
powers after adding the two terms. On replacing
$s_\mu^2$ by $a_\mu(2-a_\mu)$ and $E^2$ by $1+2B$
the $647$ monomials equal $2(1+2B)Q_{\rm poly}$
identically. No permutation averaging or numerical
interpolation is needed.

## 4. Positivity on the whole box

Both polynomials in (7) are nonnegative on
$0\le a_i\le2$. So is
$$
       (12A^2+96B+24AB)(1+2B)
                      -[1]Q_{\rm poly}-[E]Q_{\rm poly}.           \tag{8}
$$
For the three polynomials in this order use degrees
$4,3,4$. With degree $d$ in each variable, transform
the monomials of exponent $j$ in that variable by
$$
            a_i^j\longmapsto
             \sum_{\substack{j\le k\le d\\\mathrm{binomial\ terms}}}
                    2^j\binom{d-j}{k-j}z_i^k.
$$
This is substitution of $2z_i/(1+z_i)$ followed
by clearing the positive denominator. The exact counts
from `box` are
$$
 \begin{array}{c|rrr}
                   & [1] & [E] & (8)\\ \hline
    \mathrm{positive}&585&204&610\\
    \mathrm{zero}&40&52&15\\
    \mathrm{negative}&0&0&0
 \end{array}
$$
giving the inequalities also on the boundary by
continuity. Both polynomials in (7) are positive
on the open box. Since $E\ge1$,
$$
 \begin{aligned}
 Q_{\rm poly}&\le E^3(12A^2+96B+24AB)
              \le 12 E^3 (4A^2+2AB),\\
 (E+1)^2 A(A+E-1)
    &=(E+1)^2 A^2+2AB(E+1)\ge E(4A^2+2AB).
 \end{aligned}
$$
In the first line $B\le3A^2/8$ by Cauchy–Schwarz
on the four axes. Thus the integrand of (6) is
between zero and twelve. The two polynomial means
in (7) are $501/2$ and $57$, by the binomial formula
in CubicIntegral §2. Already
$$
      I_{\rm mass}\ \ge\
      \frac{501/2+57}{49\cdot64\cdot8\cdot14}>0 .                 \tag{9}
$$
This proof of its sign does not require the
subdivision in the next section.

## 5. Enclosure by conditional means

Use $64$ equal intervals of $[0,\pi]$ on each axis
by evenness. On each product box use normalized
Lebesgue measure. Apply the following calculation
to the constant polynomial in (7) with $j=2$ and
to the linear coefficient with $j=1$, each as
a nonnegative weight. Use $W=E^2=1+2B$ and the
function
$$
                \frac{1}{W^{j/2}(1+\sqrt W)^2 A(A+\sqrt W-1)}.
                                                                    \tag{10}
$$
Its logarithm is convex jointly in $A,W$,
since minus log is decreasing and convex and each
inner function is positive concave. The function is
decreasing in both arguments. Its mixed derivative
is positive, since the mixed derivative of its
logarithm is
$1/(2\sqrt W(A+\sqrt W-1)^2)$ and the two first
logarithmic derivatives have the same sign.
At the origin box use just $[0,12]$ from §4.

For the lower bound use the function at the two
weighted means, by Jensen's inequality. For the
upper bound enclose $A,W$ by their extreme corners.
Apply linear interpolation in each coordinate to
(10), giving an upper bound by separate convexity.
In affine coordinates in $[0,1]$ denote the two
weighted means by $s,t$. The coefficient of the
product of the two affine coordinates is
nonnegative by the mixed derivative. Its weighted
mean can therefore be replaced by $\min(s,t)$.
Thus the four corners in order $00,10,01,11$ get
the respective weights
$$
           1-\max(s,t),\quad(s-t)_+,\quad(t-s)_+,\quad\min(s,t).
$$
The result is decreasing in each mean, by the two
linear formulas on $s\le t$ and $s\ge t$.
Multiply both bounds by the mean of the polynomial
used as weight. Vanishing weight contributes zero.

For the six required means use each polynomial,
its product with $A$, and its product with $W$.
Their separate degrees are at most five. On an
interval with angular variable $p$, endpoints
$p_0,p_1$ and $a_i=1-\cos p$, integration of
the derivative of $\sin(p)a_i^{k-1}$ gives
$$
 k\,\mathbb E a_i^k=(2k-1)\mathbb E a_i^{k-1}
       -\frac{64}{\pi}[\sin(p)a_i^{k-1}]_{p_0}^{p_1}.
$$
Use the product of these means for each monomial.
The calculation `inputs` encloses the trigonometric
values by half angles at $192$ binary fractional bits.
It uses $64$ terms of each alternating arctangent
series and the next term in Machin's identity
$\pi=16\arctan(1/5)-4\arctan(1/239)$, obtained
by the tangent addition formula. All subsequent
interval operations here are rational.

In `contract` each one-coordinate mean was rounded
down with certified error at most $2/2^{112}$.
All exact and used values are in $[0,2^k]$. Thus for
monomial coefficients $c_\alpha$ the error in
a four-coordinate mean is at most
$$
  \frac{8}{2^{112}}
        \sum_{\substack{\alpha\\\mathrm{monomials}}}
                            |c_\alpha| 2^{|\alpha|}<2^{-64},
$$
checked separately on each polynomial. On rounding
the result down to an integer $z$ in units $2^{-64}$
use the enclosure $[z-1,z+2]$ in those units.
Round the corners out, use upper means for the
lower estimate and lower means for the upper
estimate. An inconclusive positive lower weight
may use lower bound zero. In (10) all square
roots are enclosed by integer square roots,
rounded in the direction of the bound.
The multiplicity of each sorted four-tuple is
$24$ divided by the product of the factorials
of the multiplicities. Sum with those weights
and divide by $64^4$. With Python 3.13, SymPy
1.14 and NumPy 2.3.2 using object arrays the
two runs were

```text
python3 -I -B check_overlap_ward_mass_symbol_dec28.py
color, midpoint derivative and exchange trace, no odd sine terms, 647 monomials
positive box entries 585 204 610
unweighted means 501/2 57
python3 -I -B check_overlap_ward_mass_integral_dec28.py
permutation orbits 766480 boxes 16777216 enclosure 357016 363305 /10^6
```

This proves (1). Equations (1) and (9) are results
on the actual ordinary first weak symbol. They do
not estimate the higher degrees on a fluctuating
gauge history.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
