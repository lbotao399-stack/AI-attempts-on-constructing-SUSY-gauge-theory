# Polynomial bounds for the complete physical current responses

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_mass`.  
Task: Issue 149 / original Wilson B08, under Issues 104 and 15.  
Scientific parent: PR 166 at `ed2bcc35a92203f9da1ea5862642689017b81e69`.

## Statement and unchanged physical problem

Keep the original compact SU(2) Wilson gauge action, all adjoint
Majorana variables, the complete physical Gauss constraint, periodic
space and antiperiodic gluino time. The theorem concerns the original
readouts \(c_i,s_i,\tau_i\), including both readouts and every spinor
component. Work at

\[
|m|\le1/2592,\qquad \beta=4/g^2\ge4,\qquad
3\mid N,\quad N\ge36,\quad t=N/3.
\tag{1}
\]

Use the existing quantity b from the full-current input, with its
original positive physical partition and absolute-Pfaffian integral:

\[
\begin{aligned}
b&=\beta+\frac1N\log\frac{Z_{\rm abs}}{Z_m},\\
\beta\le b
&\le\beta+\frac6{N(1+m)}
        +\frac{12N^3\max(0,-m)}{1+m}.
\end{aligned}                                                     \tag{2}
\]

The second line is the already proved exact signed-mass comparison;
it is not a measured average-sign hypothesis. The current bounds below
retain the original period-N partition throughout:

\[
\boxed{\begin{aligned}
\max_{i=1,2}\{|c_i|,|s_i|,|\tau_i|\}
&\le2^{28}N^3\left(\frac b\beta\right)^2,\\
\max_{i=1,2}\{|\partial_m c_i|,|\partial_m s_i|,
                         |\partial_m\tau_i|\}
&\le\frac{2^{28}N^4(6N^3+1)}{1+m}
                         \left(\frac b\beta\right)^2,\\
\max_{i=1,2}\{|\partial_\beta c_i|,|\partial_\beta s_i|,
                         |\partial_\beta\tau_i|\}
&\le2^{41}N^7\left(\beta+\frac b\beta\right)
                         \left(\frac b\beta\right)^2.
\end{aligned}}                                                    \tag{3}
\]

Each derivative in (3) holds the other bare parameter fixed. The
original currents, their temporal clovers and their mass/coupling
marks are unchanged. The previous exponential spatial-volume factor
and short-period partition ratio are absent. The powers in (3) are
not smallness estimates at the B08 signal scale. In particular this
theorem does not establish a determinant margin, a nonzero Ward-mass
slope, compatible locality/source bounds or an interacting trajectory.

## 1. All electric moments in the full physical trace

Use the original kinetic-centered transfer and normalized state

\[
T=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
Z_m=\operatorname{Tr}_{\rm physical}T^N,\qquad
\rho=T^N/Z_m.
\tag{4}
\]

For one spatial bond, its positive Casimir is the sum of minus the
squares of its three skew left generators. The positive operator
\(\sqrt{I+4\,\mathrm{Casimir}}\) has eigenvalues \(l+1\), for every
SU(2) label \(l=0,1,2,\ldots\). It commutes with K and the physical
gauge constraint. All these labels remain in every formula below.

Let r be a positive integer. Apply Schatten Holder to
\(T^{1/2}(I+4\,\mathrm{Casimir})^{r/2}T^{1/2}\) and \(T^{N-1}\).
Its exact normalized form is

\[
\left[\operatorname{Tr}\rho(I+4\,\mathrm{Casimir})^{r/2}\right]^N
\le\frac{\operatorname{Tr}_{\rm physical}
\left[(I+4\,\mathrm{Casimir})^{r/4}
 T(I+4\,\mathrm{Casimir})^{r/4}\right]^N}{Z_m}.
\]

After cyclically composing the N factors in its Schatten N-norm, the
kinetic kernel on this bond is replaced on every temporal slab by
its **complete** central character series

\[
\sum_{l=0}^{\infty}(l+1)^r(l+1)\lambda_l(\beta)\chi_{l/2},
\qquad
\lambda_l(\beta)=\frac{2e^{-\beta}I_{l+1}(\beta)}{\beta}.
\tag{5}
\]

The original slice density, every fermion coefficient and all other
kinetic bonds remain. This is an exact trace composition, not an
operator order comparison of noncommuting products. The physical
Gauss restriction is retained throughout; the Casimir commutes with
that restriction. Restoring the original temporal holonomy therefore
gives exactly the original vacuum Pfaffian and the changed scalar
kernels (5). The original one-plaquette weight is at least
\(e^{-2\beta}\), and \(|\chi_{l/2}|\le l+1\). Thus

\[
\operatorname{Tr}\rho(I+4\,\mathrm{Casimir})^{r/2}
\le e^{2\beta+N^{-1}\log(Z_{\rm abs}/Z_m)}
 \sum_{l=0}^{\infty}(l+1)^r p_\beta(l),\qquad
p_\beta(l)=(l+1)^2\lambda_l(\beta).
\tag{6}
\]

Every sum in (5)--(6) converges absolutely, including arbitrary
polynomial moments: the positive Bessel series has factorial decay
in l. The weighted kinetic half-factor is Hilbert--Schmidt at each
finite regulator, so the displayed Holder products are trace class.
No finite representation selection or modified current is used.

The exact generating identity
\(\sum_{n\in\mathbb Z}I_n(\beta)e^{zn}=e^{\beta\cosh z}\)
and two derivatives in z give

\[
\begin{aligned}
\sum_{l=0}^{\infty}e^{l+1}p_\beta(l)
&\le2[\cosh1+\beta\sinh^2 1]\,
                 e^{\beta(\cosh1-1)}\\
&\le9\beta e^\beta,\qquad \beta\ge4.
\end{aligned}                                                     \tag{7}
\]

For the last line, \(\cosh1\le2\), \(\sinh1\le2\), and
\(4+8\beta\le9\beta\). The power-series inequality
\((l+1)^r\le r!e^{l+1}\) now yields

\[
\operatorname{Tr}\rho(I+4\,\mathrm{Casimir})^{r/2}
\le9\beta r!e^{3\beta+N^{-1}\log(Z_{\rm abs}/Z_m)}
\le r!e^{4b}.
\tag{8}
\]

Here \(9\beta\le e^\beta\) for \(\beta\ge4\): at \(\beta=4\) this
follows from \(e\ge8/3\), and \(e^\beta/\beta\) is increasing.
For any positive integer p, take \(r=p\lceil4b\rceil\) in (8)
and apply the scalar moment inequality in the full positive state.
Since \(r!\le r^r\), \(e<3\), and
\(\lceil4b\rceil\le5b\), this proves

\[
\boxed{
\operatorname{Tr}\rho(I+4\,\mathrm{Casimir})^{p/2}
\le3(5pb)^p.}
\tag{9}
\]

The moment order used in its proof may grow with b. The complete
character series and complete physical state still occur at that
order. Equation (9) is an unconditional polynomial estimate on the
original signed cap after substitution of (2).

## 2. The unmodified electric current and the coupling kinetic mark

Keep the original outgoing-plus-incoming color derivative
\(D_i^j=L_e^j+R_b^j\), with generators \(-i\sigma_j/2\), and the
original contracted physical operator

\[
J=\sum_{j\ \mathrm{color\ axes}}c^jD_i^j.
\tag{10}
\]

Each complete canonical row has norm one and commutes with these
gauge derivatives. The contraction in (10) preserves the physical
space. On a pair of bond labels, its norm and its adjoint norm are
at most \(3(l_e+l_b)/2\). This statement concerns every pair of
labels and does not restrict the operator to a retained subset.
The full joint Casimir functional calculus and
\((a+b)^p\le2^{p-1}(a^p+b^p)\), followed by (9), give

\[
\max\{\operatorname{Tr}\rho|J|^p,
          \operatorname{Tr}\rho|J^\dagger|^p\}
\le3^{p+1}(5pb)^p,
\qquad
\max\{\|J\|_{\rho,16},\|J^\dagger\|_{\rho,16}\}\le480b.
\tag{11}
\]

Here \(\|A\|_{\rho,p}=(\operatorname{Tr}\rho|A|^p)^{1/p}\)
is the displayed positive moment, not an assertion that this formula
is a norm on arbitrary noncommuting products. Both orders of the
unmodified odd current are included.

The exact positive series for the kinetic eigenvalues also gives

\[
|\partial_\beta\log\lambda_l|
\le1+\frac l\beta+\frac{\beta}{2(l+2)}
\le1+\frac{l+1}{\beta}+\frac\beta4.
\tag{12}
\]

The full kinetic derivative is
\(\partial_\beta K^{1/2}=\tfrac12(\partial_\beta\log K)K^{1/2}\).
The self-adjoint operator \(\tfrac12\partial_\beta\log K\) is the
sum over all \(3N^3\) spatial bonds of their half logarithmic scores.
These are simultaneous functions of the full commuting Casimirs.
Using (9), the scalar triangle inequality in their joint spectral
measure, and \(3^{1/16}<2\), yields

\[
\boxed{
\left\|\tfrac12\partial_\beta\log K\right\|_{\rho,16}
\le\frac{3N^3}{2}
       \left(1+\frac\beta4+\frac{160b}{\beta}\right)
\le2^{10}N^3\left(\beta+\frac b\beta\right).}
\tag{13}
\]

This score need not be bounded in operator norm. The actual full
moment (13), rather than a fictitious uniform kinetic score, is used
below.

## 3. Exact temporal-current placement on the kinetic transfer

The canonical source and the incoming/outgoing signs are those of
[the full physical current proof](sources/physical_current_review.md).
The original hopping-field, coherent-source and oriented Berezin
normalization factors cancel coefficientwise before differentiation,
as in the pinned complete mass-response theorem. These are the original
bare current readouts; a separately chosen factor such as S/g would
have its explicit coupling derivative as well.
For a temporal clover, differentiation of its two neighboring Wilson
kinetic kernels gives the exact one-density primitives

\[
\begin{aligned}
\frac1\beta\sum_j[D_i^j(c^jT)+(c^jT)D_i^j]
&=\frac1\beta\left[2JT-\sum_jc^j[D_i^j,T]\right],\\
\frac1\beta\sum_j[D_i^j(Tc^{j\dagger})+(Tc^{j\dagger})D_i^j]
&=\frac1\beta\left[-2TJ^\dagger
                    +\sum_j[D_i^j,T]c^{j\dagger}\right].
\end{aligned}                                                     \tag{14}
\]

Both incident bonds and both neighboring temporal plaquettes occur
in D and the anticommutator in (14). Hence all four original clover
leaves occur. No electric source has been replaced by a bounded or
spectrally restricted current.

Here is the exact padding and trace placement. Write \(M_g=(vF)^{1/2}\)
as in the pinned strip theorem. For this identity only, \(X_1,X_2\)
are the two complete middle insertions, including the original
coherent ordering and differentiated kinetic kernels when present.
For any nonnegative integers a and b, ordinary factor composition gives

\[
\begin{aligned}
&\operatorname{Tr}\big[(M_gKM_g)^aM_gKX_1KM_g
                 (M_gKM_g)^bM_gKX_2KM_g\big]\\
&=\operatorname{Tr}\big[T^{a+1}(K^{1/2}X_1K^{1/2})
                  T^{b+1}(K^{1/2}X_2K^{1/2})\big],\\
T^{a+1}&=K^{1/2}M_g(M_gKM_g)^aM_gK^{1/2}.
\end{aligned}
\]

This displays every boundary factor. For a temporal clover, its
middle insertion is the exact combination of \(D(c^jvF)\) and
\((c^jvF)D\) supplied by its four leaves. Since D and c commute
with the kinetic half-factor, \(K^{1/2}XK^{1/2}\) is exactly (14).
For a magnetic clover it is its complete coherent slice primitive.
Taking \(a=N-u-2\), \(b=u-2\) in the full two-strip trace therefore
leaves

\[
-\frac1{N^3Z_m}\operatorname{Tr}_{\rm physical}
\left[T^{N-u-1}
  (\text{probe one-density primitive})
  T^{u-1}(\text{sink one-density primitive})\right].
\tag{15}
\]

The minus sign and original odd order are the published source signs.
The total number of full density steps is exactly
\((N-u-1)+(u-1)+1+1=N\). This identity uses ordinary products and
cyclicity on the complete physical space, without an inverse transfer
or an omitted boundary derivative. For local point sources, omit the
spatial average in (15); spatially summing the sink then gives the
original readout convention.

In (14), J is at an end of its one-density step. A magnetic primitive
or a commutator primitive has the form \(T^{1/2}HT^{1/2}\) with a
bounded physical H. Thus the actual operator placement can move by
at most half a time step from the primitive midpoint. The centered
differences forming s and tau are the original two translates
\(u=t+1,t-1\), with coefficients \(1/2,-1/2\). Consequently the
two current anchors are separated in both directions by at least
\(N/3-2\ge N/4\) under (1). Their full source supports are disjoint.

To bound the complete bounded primitive, use
\([D_i^j,T]=K^{1/2}D_i^j(vF_m^{\rm can})K^{1/2}\).
Each spatial link touches four spatial plaquettes. Each single
generator differentiates a plaquette cosine by at most one half.
There are two incident bonds in D, so

\[
|D_i^j\log v|\le4\beta,\qquad
\left|D_i^j\partial_\beta\log v\right|\le4.
\tag{16}
\]

The complete local gauge-density bound supplies
\(\|F^{-1/2}(D_i^jF)F^{-1/2}\|\le12/(1+m)\), including both
incident links. Also \(\|F^{-1/2}c^jF^{1/2}\|\le(1+m)^{-1/2}\).
Thus the commutator primitive in (14) has bounded middle factor at
most

\[
\frac{12}{\sqrt{1+m}}
 +\frac{36}{\beta(1+m)^{3/2}}.
\tag{17}
\]

The factor 3 for the three color axes is explicit. The creator order
has the adjoint bound. The bounded middle factor follows by the
quadratic-form factorization through \(K^{1/2}(vF)^{1/2}\). Its polar
factor is used only to identify the exact bounded insertion at this
fixed parameter; its derivative will not be frozen or estimated by
an inverse physical transfer.

For all four original spinor outputs, each unit Clifford row has
absolute row sum at most 2. There are three electric and three
magnetic planes. Each magnetic color row has Euclidean norm at most 2,
because the original clover has fundamental norm at most 1.
Taking the four squared output bounds gives the following complete
one-current budget in a thermal word: the coefficient sum of J or
its adjoint costs at most \(24/\beta\), and the sum of bounded
middle factors costs at most

\[
\frac{168}{\sqrt{1+m}}
 +\frac{432}{\beta(1+m)^{3/2}}.
\tag{18}
\]

The magnetic part contributes 24 in the first numerator; the electric
commutator part contributes 144 and 432. The same budget holds for S0
and T0: the exact identity \(T_0=(\gamma_0\chi-S_0)/2\) takes one
half of each complete budget, retaining all spinors. It does not
assign the same budget to twice T0.
Equations (11), (18), \(1+m\ge1/2\), and \(\beta\ge4\) give

\[
\frac{24}{\beta}(480b)
 +\frac{168}{\sqrt{1+m}}
 +\frac{432}{\beta(1+m)^{3/2}}
\le11520\frac b\beta+768
\le2^{14}\frac b\beta.
\tag{19}
\]

The original C and \(C\gamma_0\) readouts add no missing spinor
factor. Section 4, equations (19)--(20), of the pinned
[full-strip adjoint theorem](sources/full_ward_defect_adjoint.md)
converts them exactly to full four-spinor pairings with the identity
or \(\gamma_0\) acting on one current. Replacing every plane matrix
by its product with \(\gamma_0\) preserves its operator norm one,
so the same per-row and four-output budget just computed applies.
Cauchy--Schwarz on the resulting four output bounds gives the product
of the two complete budgets; there is no additional factor four.

## 4. Same-period Holder estimates with a complete marked word

For any of the unbounded physical factors in (11) or (13), the
Araki--Lieb--Thirring trace inequality gives

\[
\begin{aligned}
\|A T^{N/16}\|_{16}^{16}
&=\operatorname{Tr}(T^{N/16}A^\dagger A T^{N/16})^8\\
&\le\operatorname{Tr}(T^N|A|^{16}),\qquad
\|T^{N/16}A\|_{16}^{16}
\le\operatorname{Tr}(T^N|A^\dagger|^{16}).
\end{aligned}                                                     \tag{20}
\]

This is the \(r=8,q=1\) case of H. Araki, *On an inequality of Lieb and
Thirring*, Letters in Mathematical Physics 19 (1990), 167--170,
DOI [10.1007/BF01045887](https://doi.org/10.1007/BF01045887).
The two positive inputs in that trace inequality are
\(T^{N/8}\) and \(A^\dagger A\), respectively.
The moment bounds above supply its trace-class hypotheses here. The
inequality applies to the entire positive operators and forms; no
physical eigenstates are selected. The notation \(\|\cdot\|_{16}\)
means the Schatten 16 norm, with the full physical trace.

For two current anchors and one additional bounded or kinetic mark,
choose the arc between the current anchors which has no mark in its
interior. Its length is at least N/4. Give N/16 of this heat to each
current at its two ends. The other arc has length at least N/4;
the mark has distance at least N/8 to one of its ends, so N/16 of
heat on that side can be assigned to it if it is unbounded. Coincident
marks use opposite adjacent arcs, with no exchange of operator order.
Every assigned heat segment is disjoint. All remaining nonnegative
transfer powers keep their original order.

Apply Schatten Holder with exponent 16 to each of these at most three
unbounded factors and its assigned heat, operator norm to every
bounded insertion, and exponent \(N/a\) to each remaining heat
factor \(T^a\). The reciprocals add to one. Equation (20) shows
that their partition factors multiply to exactly \(Z_m\), which
cancels the original denominator. In particular, the two-current
bound is the square of (19), and a single bounded mark multiplies it
by its actual operator norm. A single kinetic mark multiplies it by
the actual full moment (13). This argument preserves every original
factor and the common period N; no shorter-period partition appears.

## 5. Complete coincident mass marks

Use \(L=EG^{1/2}\) only in this calculation of the existing density
factor, so \(F=LL^\dagger\). Its uniform mass derivative is

\[
L'=\frac12L\left[
\operatorname{tr}_{\rm one\ particle}B_m^{-1}I
 -c^\dagger B_m^{-1}c\right].
\tag{21}
\]

This bracket lies between 0 and \(6N^3/(1+m)\). The complete
gauge mark balanced by L is the Hermitian quadratic expression in
the pinned gauge-density theorem:

\[
\begin{aligned}
L^{-1}(D F)L^{-\dagger}
={}&\operatorname{tr}(B_m^{-1}D B_m)I
-c^\dagger B_m^{-1/2}(D B_m)B_m^{-1/2}c\\
&-\tfrac12c^TB_m^{-T/2}(D A_{\rm can})B_m^{-1/2}c
 -\tfrac12c^\dagger B_m^{-1/2}(D A_{\rm can})^\dagger
                   B_m^{-T/2}(c^\dagger)^T.
\end{aligned}                                                     \tag{22}
\]

All the inverses in (21)--(22) concern the finite canonical density
factor or the gapped one-particle spatial matrix, not a physical
transfer inverse. Since \(B_m'=I\), differentiating the full right
side of (22) gives the trace-norm prices

\[
\left\|L^{-1}(D F)L^{-\dagger}\right\|
\le\frac{12}{1+m},\qquad
\left\|\partial_m\{L^{-1}(D F)L^{-\dagger}\}\right\|
\le\frac{12}{(1+m)^2}.
\tag{23}
\]

Indeed each differentiated half power contributes
\(-\tfrac12B_m^{-3/2}\). The number-conserving trace and quadratic
remain complementary subset sums. The Hermitian pairing contribution
remains half the full antisymmetric trace norm. Both incident bonds
have \(\|D B_m\|_1,\|D A_{\rm can}\|_1\le8\), giving
\(8+8/2=12\), with every canonical mode retained.

Differentiate \(DF=L(L^{-1}DFL^{-\dagger})L^\dagger\) and center
each endpoint bracket in (21) at \(3N^3/[2(1+m)]\). Equations
(21)--(23) prove

\[
\left\|F^{-1/2}\left[D(\partial_mF)
       -\frac{3N^3}{1+m}D F\right]F^{-1/2}\right\|
\le\left(\frac{3N^3+1}{1+m}\right)\frac{12}{1+m}.
\tag{24}
\]

The complete coherent source mark is obtained by replacing its middle
density, e.g. \(c_I F c_J^\dagger\mapsto c_I F'c_J^\dagger\),
before taking bounds. Thus every coincident contact and every creator
ordering is retained. Equation (24) and the same row bound used in
(17) show that the centered **coincident current** mass mark costs at
most \((3N^3+1)/(1+m)\) times its full budget (19).

For an ordinary transfer step the centered mark costs only
\(3N^3/(1+m)\): use the exact relative order
\(0\le T'\le6N^3T/(1+m)\) and its bounded quadratic-form
factorization. In a source-bearing electric primitive the kinetic
term is \(J T'\) or its adjoint, while the commutator mark is precisely
the mixed derivative (24), together with \((D\log v)F'\).
There is no omitted source normalization or moving-polar derivative.

The numerator in (15) has exactly N full density steps. Centering
its full derivative subtracts \(3N^4/(1+m)\) times that numerator.
Holder therefore bounds it by
\(N(3N^3+1)/(1+m)\) times the square of (19).
The centered logarithmic partition derivative has modulus at most
\(3N^4/(1+m)\). Differentiating the actual quotient yields, for a
local pair, the total price

\[
\frac{N(3N^3+1)}{1+m}+
\frac{3N^4}{1+m}=
\frac{N(6N^3+1)}{1+m}.
\tag{25}
\]

Spatially summing its sink multiplies this bound by \(N^3\).
Both centered-difference coefficients have total absolute value one.
This proves the first two lines of (3), with the exact normalization
derivative included.

## 6. Complete coupling marks

The original canonical density F has no beta dependence. The spatial
Wilson multiplication satisfies

\[
\partial_\beta v=
-\left[\sum_{p\ \mathrm{spatial}}
       \left(1-\tfrac12\operatorname{tr}U_p\right)\right]v,
\qquad |\partial_\beta\log v|\le6N^3.
\tag{26}
\]

Every kinetic half-factor has the actual unbounded mark
\(\tfrac12\partial_\beta\log K\) from (13). There are exactly
2N such halves and N spatial multiplications in the original thermal
word. The same count holds after the exact padding in (15).
The kinetic score commutes with c and with every left/right gauge
generator, so differentiating either electric primitive (14) puts
that score at its two ends, with the original order unchanged.

At a source-bearing spatial multiplication, differentiating the
commutator also produces
\(c(D\partial_\beta\log v)F\). By (16), its complete spinor-column
price, including the three electric planes, is at most
\(144/[\beta\sqrt{1+m}]\le72\). This is smaller than one full
current budget (19). Thus the two source locations cost at most two
additional copies of that budget. The explicit \(1/\beta\) in
each electric primitive contributes at most \(2/\beta\) more.
These terms are required even though the original clover polynomial
is beta independent: the representation (14) is beta dependent.

The derivative of the unnormalized local-pair numerator, divided by
the fixed original \(Z_m\), is consequently bounded by

\[
\left[
2N\left\|\tfrac12\partial_\beta\log K\right\|_{\rho,16}
+6N^4+2+\frac2\beta\right]
\left(2^{14}\frac b\beta\right)^2.
\tag{27}
\]

The original partition logarithmic derivative has modulus at most
\(2N\|\tfrac12\partial_\beta\log K\|_{\rho,16}+6N^4\).
Combining its contribution with (27), using \(2+2/\beta\le N^4\),
and then (13), gives

\[
\begin{aligned}
4N\left\|\tfrac12\partial_\beta\log K\right\|_{\rho,16}
+13N^4
&\le2^{13}N^4\left(\beta+\frac b\beta\right),\\
|\partial_\beta(\text{local full-current readout})|
&\le2^{41}N^4\left(\beta+\frac b\beta\right)
                        \left(\frac b\beta\right)^2.
\end{aligned}                                                     \tag{28}
\]

The spatial sum adds the exact factor \(N^3\), proving the last
line of (3). Every kinetic, spatial, source and normalization mark
has been counted; no boundedness of \(K^{-1}\partial_\beta K\)
has been assumed.

## 7. Original connected determinant and defect

On the original domain \(c_2>0\), the complete normalized determinant
derivative is exactly

\[
\begin{aligned}
\partial\frac{c_1\tau_2-c_2\tau_1}{c_2^2}
={}&\frac{(\partial c_1)\tau_2+c_1(\partial\tau_2)
 -(\partial c_2)\tau_1-c_2(\partial\tau_1)}{c_2^2}\\
&-2\frac{\partial c_2}{c_2^3}(c_1\tau_2-c_2\tau_1).
\end{aligned}                                                     \tag{29}
\]

Here \(\partial\) is either complete bare derivative in (3). The
common physical partition cancels from this quotient before any
estimate. Retaining the connected last term, its derivative is
bounded by the corresponding derivative bound from (3), multiplied by

\[
\frac{|\tau_1|+|\tau_2|}{c_2^2}
+\frac2{c_2}
+\frac{2|c_1\tau_2-c_2\tau_1|}{c_2^3}.
\tag{30}
\]

Only \(|c_1|\le c_2\), the exact physical chi Gram, was used here.
The first line of (3) also supplies every value in (30). There is no
new independent partition-floor requirement.

The same calculation with s in place of tau bounds the actual defect
determinant, since the complete physical strip identity, proved in
Section 3, equations (14)--(15), of
[the pinned full-strip theorem](sources/full_ward_defect_adjoint.md), is

\[
T_{B_0}^{(4)}=-T_{\partial_0^cS_0}^{(4)}-mT_\chi^{(4)},\qquad
c_1b_2-c_2b_1=-(c_1s_2-c_2s_1).
\tag{31}
\]

Differentiate the entire identity (31). This retains the implicit
mass and coupling response of the full B0 kernel, its point-split
cubic coefficient and its contacts. In particular a coupling mark
of its explicit \(g^2\) coefficient is included. The explicit mass
term cancels in the full determinant and in its derivative; it is
not removed from a coincident bare source polynomial.

At any prescribed running coupling, including
\(g_N^2=K_0/\log N\) with the given positive trajectory constant,
substitute \(\beta_N=4\log N/K_0\) into (2)--(3) whenever
\(\log N\ge K_0\). This produces exact polynomial powers of N
and the displayed logarithms. The bare g derivative follows from
\(\partial_g=-8g^{-3}\partial_\beta\). This does not identify a
fixed-output-coupling derivative or prove its inverse-coupling supplier.

The theorem supplies complete physical first responses with polynomial
finite-volume prices. Their possible size and the necessary original
signal denominators remain explicit. It proves neither small relative
response nor the full original B08 acceptance.

## Verification scope

The companion verifier reports 163521 exact declared checks. It checks
positive-weight replication, every Laurent label in the complete
Bessel coefficients through formal beta degree 24, the displayed
constant arithmetic, and 40716 temporal heat-allocation placements.
Its mixed gauge--mass fixture retains all 64 states of six fermionic
modes, with nonreal pairing and noncommuting one-particle gauge marks;
it checks the complete density identities, one coherent word of each
degree from 0 through 12, and all 36 canonical contact identities.
Its separate eight-state auxiliary current fixture retains both gauge
labels and all four states of two fermionic modes, including all four
spinor outputs, exact strip padding, both complete first derivatives,
positive-weight replication and the same-period trace inequality.
The three padding periods are 12, 15 and 18: these test exact algebra,
not the theorem's physical period range. None of these fixtures is
an SU(2) quadrature or a physical representation cutoff. Analytic
uniformity and the complete physical theory are supplied by the proof
above, not inferred from these finite checks.
Separate internal AI review is required before acceptance; no external
human or formal-proof verification is claimed.
