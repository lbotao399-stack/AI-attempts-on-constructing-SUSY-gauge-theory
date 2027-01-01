# From an imaginary-axis pencil to a centered deletion

The gauge integral is Haar probability on the doubled lattice. Write $V=N^4$ for the number of **fermion** sites and $d=12V$ for the number of component labels. All formulas use the same cutoff, bare coupling and opposite seam. We differentiate only the fermion mass.

## 1. Pointwise sign and orientation

At any regular field the overlap is $D=(I+U_*)/2$ with $U_*$ unitary. A zero determinant of $D+z(I-D)$ supplies a nonzero vector $v$ with

$$
(1+z)v=-(1-z)U_*v.
$$

Taking squared norms gives $\Re z=0$. This argument includes the endpoints $z=\pm1$ without dividing by either scalar. The charge matrix is invertible. The determinant identity for the Berezin integral therefore puts every root of the fixed-field polynomial on the imaginary axis. The argument concerns the polynomial *before* averaging. See [Pencil](TargetMassCoefficients/Pencil.lean) and [Point](TargetMassCoefficients/Point.lean).

Orient the point polynomial by dividing by the field-independent `massIntegral`. The real positive-mass theorem gives strictly positive evaluations on $(0,1]$. Agreement with its conjugate polynomial on this infinite set makes its coefficients real. Strip one $z$ at a zero root and $z^2+s^2$ at a pair $is,-is$ with $s\ne0$. The quotient remains positive on $(0,1]$ and all its roots still lie on the imaginary axis. Induction on the degree starting at a positive constant proves coefficientwise nonnegativity, including for nonzero kernel dimension. [Roots](TargetMassCoefficients/Roots.lean), [Factor](TargetMassCoefficients/Factor.lean) and [Positive](TargetMassCoefficients/Positive.lean) give this argument for general complex polynomials.

The same orientation makes $Z_0/\mathrm{massIntegral}$ strictly positive. Multiply by the nonnegative Wilson weight, divide by this oriented constant, and extend by zero where the Wilson weight is zero. Thus $p_j\ge0$ for every coefficient retained in the finite polynomial. Integration, finite summation and the triangle inequality give

$$
P(0)=1,\qquad
|P(z)|\le P(t)=\sum_{j=0}^{d}t^j\int |p_j(U)|\,dU
\quad (|z|\le t).
$$

At positive $t$ subtract the constant **before** retaining the second coefficient. The result is $Q\le(P(t)-1)/t^2$. [Density](TargetMassCoefficients/Density.lean) and [Partition](TargetMassCoefficients/Partition.lean) use the actual vacuum integral. Neither a fieldwise inverse Pfaffian nor an index assumption is needed here.

## 2. Two ordered equations

Suppress $U$. Put $A=CD$, $H=C(I-D)$, $G=\mathrm{gaussianOn}(A)$ and $S=\mathrm{form}(H)$. Apply the functional $f$ given by the top coefficient times the Wilson weight divided by $Z_0$. Then

$$
p_0=f(G),\qquad p_1=f(GS),\qquad 2p_2=f(GS^2),\qquad
X_{ij}=f(G\lambda_i\lambda_j),\quad
Y_{ij}=f(GS\lambda_i\lambda_j).
$$

The left derivative of the form is $-\sum_k A_{ik}\lambda_k$. Integrating the derivative of $G\lambda_j$ and of $GS\lambda_j$ in the exterior algebra gives

$$
AX=-p_0I,\qquad AY+HX=-p_1I .
$$

Contracting the two slots in the displayed order also gives
$\operatorname{tr}(HX)=-2p_1$ and $\operatorname{tr}(HY)=-4p_2$. The second factor of two in the latter identity comes from the Taylor factorial. [Entries](TargetMassCoefficients/Entries.lean) and [Parts](TargetMassCoefficients/Parts.lean) track the order and signs.

The two complementary directions obey $H^*A+A^*H=0$ and $A^*A+H^*H=I$. These follow by expanding $D=(I+U_*)/2$ and using $C^*C=I$. Take the trace of
$(HX)^*(AY)+(AX)^*(HY)=0$ and substitute the two equations. This gives

$$
\|HX\|_F^2=2|p_1|^2+4\overline{p_0}p_2,\qquad
\|X\|_F^2=d|p_0|^2+\|HX\|_F^2.
$$

For $C^2=-I$ the onsite contact is $-C^{-1}=C$. Indeed,
$HX=CX-AX=C(X-Cp_0)$. Therefore the first norm is precisely the square for the word $\lambda_i\lambda_j-C_{ij}$. No change in slot order is implicit. This is the sign convention of [packet 111](../native_referee_source_packet111_20261230/PR1639-Step25-actual-raw-exact-separated-variation-to-centered-Wick-equation-deletions-dec30.md). See [Square](TargetMassCoefficients/Square.lean), [Identity](TargetMassCoefficients/Identity.lean), [Subtract](TargetMassCoefficients/Subtract.lean) and [Word](TargetMassCoefficients/Word.lean).

## 3. Zero atoms, events and insertions

For any measure $\nu$ dominated by Haar let $a_j=\int p_j\,d\nu$. The raw square identity, the scalar triangle inequality and Cauchy–Schwarz give

$$
\int\|X\|_F\,d\nu\le\sqrt{a_0(da_0+4a_2)}+\sqrt2\,a_1.
$$

Under the index guard from [the preceding packet](../target_centered_susceptibility_20270101/TargetCenteredSusceptibility/Guard.lean), $p_1$ vanishes pointwise. Hence $X=0$ wherever $p_0=0$, although $p_2$ can still contribute there. With $g=\|X\|_F/p_0$ extended by zero, [`gain_exact`](TargetMassCoefficients/Energy.lean) keeps the missing term,

$$
\int g^2p_0\,d\nu+4\int_{\{p_0=0\}}p_2\,d\nu=da_0+4a_2.
$$

For the centered pair use $\|X-Cp_0\|_F=2\sqrt{p_0p_2}$ directly. It gives the [weighted inequality](TargetMassCoefficients/CenterBound.lean) for every real $w$ with $\int w^2p_0\,d\nu<\infty$. Applied to $w=\|L(U)\|_F$ this proves the measurable insertion estimate of the [README](README.md). This step retains absolute values outside the exact ordered coefficient sum and inside the gauge integral.

For the one-letter deletion, $L$ has one nonzero row $bD'$. The regular support gives integrability, and [Strike](TargetMassCoefficients/Strike.lean) identifies the ordered marked word before integration. In [Array](TargetMassCoefficients/Array.lean) one may substitute either the single mass bound or the four fitted readings on the same array. The index guard, fixed bare coupling and the prescribed normalization are essential to the displayed use. Multi-letter responses, contact propagation and a uniform price for this physical $Q$ require further input.
