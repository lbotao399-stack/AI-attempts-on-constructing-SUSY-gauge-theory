# The mixed Gaussian term and the quadratic displacement

OpenAI Codex, 2027-01-01. We transfer the
[mixed sign](../../research/overlap_adjoint_20261205/overlap_occupied_mixed_dec24.md)
and [local comparison](../../research/overlap_adjoint_20261205/overlap_occupied_generated_dec24.md)
to the same geometry as [components](components.md). Here $E=0$
and $z=0$. The incoming $K$ may have the full allowance there.
With the output gauge coupling set to $\beta+u_{g,s}+u_{f,s}$
and the prescribed loop row, the new regular part before further
normalization has bound
\[
 C_{L,h}\{g^2(1+b)^j+g^3(1+b+S_y)^j\}=o(w(x)/L)                      \tag{1}
\]
for a fixed exponent $j$, in the six-derivative norm with its
intermediate support reserves. The exceptional price of components
persists. The absence of $S_y$ in the first term is important.

## 1. Matching the common integral

In [components (4)](components.md) separate the pure gauge terms.
For these use [bulk cumulants and curvature conversion §§3–5](../../research/overlap_november_uv_suppliers_20270102/inherited_contraction_and_cumulants.md).
Specifically the no-seed rows of (14.4)
have the classical input coefficient $\beta$, unscaled loop
and the kinetic change $u_{g,s}$. Their affine mean, windows,
Haar factors and complete tree law are unchanged. With no incoming
regular vertex the comparison of Lemma 14.1 and the conversion
(15.1)–(15.6) apply with $\delta=0$, the bounded loop radius of
stationary §2, derivative order six and direction power two.
The stipulated analytic path jets, translation match through
degree four, unit metric and exponentially small finite-mesh error
are those checked there. The powers $\beta^r$ factor out of the
polynomial moments because the physical covariance is $C/\beta$.
Hence the real coefficient comparisons apply separately to the
same tensors on the complex band. Removing profiles on these
polynomials costs $g^{-C}p e^{-c_L S_y^2/(1+b)^C}$ there by the
bounded-cover marginal in components §4. By (15.6) the remaining
error is $\le pg^3$ including the $e^{-c_L b}$ terms. Keep the
degree-zero terms of power $\beta^{-1}$ at cost $C_Lg^2(1+b)^j$
as in [bulk cumulants §3](../../research/overlap_november_uv_suppliers_20270102/inherited_contraction_and_cumulants.md). Use the positive exponent, reversing the action sign.
The clipped base shift has failed-test attachments of hit at most
$C_L(1+b)^j t'$ by the direct and selected row bounds. Replacing
the classical correction coefficient by $\beta+u_{g,s}$ on good
paths costs $C_L(t')^3$. The additional $u_{f,s}$ compensation
already includes all parts of that clipped action.

For the rest, denote by $W_1,W_2$ the linear and quadratic
link-log parts of
\[
 W=I_s-I_{s+1}+\log\lambda_0-\log\lambda_0(1,1)+
                 u_{f,s}\mathcal A'+(Y_0-C_s)_{ij}p_i h_j .
\]
The short formulas use their actual masks and profiles. Let $R_3$
be the classical residual cubic in **positive action** convention,
with $\beta$ removed. The additional contribution to (4) is
\[
 \mathbb E(W_1+W_2)-\beta\operatorname{Cov}(W_1,R_3)
                       +\tfrac12\operatorname{Cov}(W_1,W_1).        \tag{2}
\]
A term can have four exterior legs. Pair with the original
multiplicities and bilinear signs. Only remove the profiles of
the polynomials, at the preceding large-$Z$ error. With $j_0$
Gaussian pairs a term of original power $q_0$ and $\nu$ field
arguments has power $r=q_0-j_0$ and degree at least $\nu-2j_0$
since the mean has zero constant. The three input types
$(q_0,\nu)$ are $(0,1)$, $(0,2)$ and $(1,4)$, including the
products of means. Thus the old indicator costs at most
$C_{L,h}(1+b)^C|\beta|^r(t')^{\nu-2j_0}\le pg$ before
cancellation. This includes normalized derivatives by (10.20).

Root at the first occupied entry, diagonal for the log and
first endpoint for the graph. Enlarge all masks in that sum
to one translated rectangle of radius $C_L b$. Overlapping
second entries are within that distance. The exact signed mask
differences meet flags and have enlarged hit $\le pg$, hence
can be attached by components §5. On the common rectangle use
one axial gauge at the root with final inverse transports back
to the two or four actual slots. Use identical transports in
the product of means and the joint moment. This is a zero-
constant change of the logarithmic coordinates, preserving
valuation. Through six derivatives the paths cost powers of
$1+b$. Keep through degree $2+2r$. The remainder costs
$C_{L,h}(1+b)^C|\beta|^r ((1+b)^Ct')^{3+2r}\le pg^3$ by
Taylor, since each differentiated argument also brings one
$t'$ up to a polynomial. For $r=-1$ only degree zero remains.
It costs $C_{L,h}g^2(1+b)^C$ with the exact slot transports.
In particular a constant four-slot tensor need not vanish.
The only other pairs of power and degree are $(0,1),(0,2),(1,4)$.

## 2. Ideal identity at a fixed tree

Write $B$ for the coarse log, $a$ for the relative fine coordinates
on the non-tree slice, $S$ for the unscaled classical action
including the bond penalty. Its Hessian inverse there at zero is
$C_0$. Write $a_{\rm lin}$ for the common linear stationary
response in these coordinates and $\nu_2$ for the quadratic
term in the mean of the ideal affine square $E_{\rm aff}$.
The true stationary shift is
\[
 a_2=-C_0\partial_a S_3(a_{\rm lin},B).
\]
In (2) set $B=\epsilon b_0$, $\beta=\epsilon^{-2}$ formally,
and use $c=a_{\rm lin}(b_0)+Z$ with $Z$ centered covariance $C_0$
in first-order variables. The first term at order $\epsilon$
is $W_1(a_{\rm lin},b_0)$. The second-order coefficient is
\[
 \mathbb E W_2(c,b_0)+(\partial_a W_1)\nu_2
    -\operatorname{Cov}(W_1(c,b_0),R_3(c,b_0))
    +\tfrac12\operatorname{Cov}(W_1(c,b_0),W_1(c,b_0)).
\]
A covariance variation cannot change the mean of a linear
centered variable. Here $R_3=(S-\mathcal A'_{\rm base}
-E_{\rm aff})_3$. Gaussian integration by parts gives the
mixed covariance as
$(\partial_a W_1) C_0\,\mathbb E\partial_a R_3(c,b_0)$.
The purely fluctuating part of this last expectation is an
invariant linear form on the octet at each free link, hence
zero. This uses the sum over **all eight** fluctuation
directions at fixed geometric tags. Even a symmetric $d^{abc}$
cannot contribute since $\sum_b d^{abb}=0$ by tracelessness
and $\sum_b(t^b)^2=(4/3)1$. Thus evaluate the derivative at
$a_{\rm lin}$. As
$\partial_a(E_{\rm aff})_3(a_{\rm lin},b_0)=-C_0^{-1}\nu_2$,
the shift minus the covariance is exactly
$(\partial_a W_1)a_2$. The degree-two term depending on $b_0$
is therefore
\[
 W_2(a_{\rm lin},b_0)+(\partial_a W_1)a_2 .
\]
The two other terms are the contractions of $W_2$ and of
$W_1 W_1/2$ with a single covariance, with no external $b_0$.
This derives the sign and avoids counting a shift twice.

Use the exact same diagonal roots as stationary §4 for the
scalar kinetic metric, including the square of the transported
row based at that row. The inherited moment subtraction is
identically zero at each old root. For a signed reversal take
the entire transformed Gram trace before apportioning its
diagonal to the transformed sites, on both sides. The
root-fixed gauge conjugates each diagonal block and fixes
its trace. Hence stationary (1) cancels the first and the
field-dependent second coefficients **at the root**, with
the stated four-seam error. The two remaining contractions
have bounded rooted sums by attaching the covariance between
the endpoints of the rooted kernels and summing inwards.

## 3. Replacement in the localized moments

Before taking the common axial coordinates use ordinary
logarithm jets, extended by zero outside the rectangle on
the torus. Retain the endpoint rotations, including their
first derivative on the linear coefficient. Restoring all
occupied path lengths costs $\epsilon_b=C_L(1+b)^C e^{-c_L b}$
per occupied root by bands §3 and stationary §3. The lift and
frame changes are literal identities on the common weak chart,
so the signed jets there are those of the uncut calculation.
Use the first, ordinary coefficient norm of (14.10)–(14.12)
for the no-seed gauge tensors. It controls the cubic sum,
mean through second order and flat covariance replacements
with the same $\epsilon_b$ after a rate reduction. The selected
inverse windows are those in components §2. Extend tensors by
zero on tree indices. The inactive identity completion then
drops out. At fixed tags subtract the product of conditional
means. Each surviving Wick term connects the two vertices.
One may now sum the second root without an unrestricted volume
factor since the cut covariance is zero on separated windows.
The difference from the ideal expression contains at least
one replacement error. Sum the bounded arity contraction from
the leaves inward using its span exponential. This leaves
$\epsilon_b$ at the first root. The no-pair term of power one
and degree four cancels in the conditional covariance.

There is also covariance of conditional means over the tree
choices. Sum the whole first occupied list at its common root
including zero covariances. The first conditional coefficient
differs by $\epsilon_b$ from the tree-independent stationary
first response by the previous replacement and root covariance.
Subtract it inside the covariance. Only $C_L(1+b)^4$ second
roots have overlapping tag windows, and each conditional mean
has a polynomial bound. Thus the total is still $\epsilon_b$
after increasing the polynomial. This controls in particular
the degree-four product without Gaussian pairs. Independence
of separated windows is used here before weighting by the
action, on the short weak branch where repairs are inactive.

Return to the common axial chart. The path derivatives,
endpoint moments and possible hits cost only fixed powers of
$1+b$. For the three remaining power-degree pairs the bound
$\epsilon_b+C_L e^{-c_L n_s}$ at an occupied root therefore fits
$pg^3$ even after multiplication by $|\beta|$. This proves
(1), since $(1+b)^j/S_x\to0$ and $g(1+b+S_y)^j\to0$.
