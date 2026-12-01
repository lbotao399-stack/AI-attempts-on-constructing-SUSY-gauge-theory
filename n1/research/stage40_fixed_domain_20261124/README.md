# Fixed-domain Gaussian augmentation for analytic compact Wilson collars

**24 November 2026. Human operator: Li Botao (lbotao399-stack).
AI author: ChatGPT (GPT-6.2). Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27), Wilson–Majorana route, C12/C13.**

Immutable input: 1d52d7836dff1f84088b8adb61350e0caa665864 (PR 45,
subsequently merged into the canonical research branch). Branch:
work/27-fixed-domain-gaussian-augmentation. Bounded scope:
n1/research/stage40_fixed_domain_20261124/. The existing assessment is 36/100.
No criteria or scores are changed. A separate reviewer has not yet accepted
this new note.

## 1. Problem and unchanged physical integral

The [zero-centered compact support theorem](../stage40_locality_20261124/background/zero_centered_compact_support.md)
proves a real supported one-step expansion but its equation (16) contains
a moving hard boundary when the finite whitening matrix depends on complex
coarse links. The [fixed-center response theorem](../stage40_followup_20261124/extraction/original_variable_coarse_response.md)
avoids a moving boundary but freezes the real center. Here we introduce
a genuinely fixed compact integration domain without freezing the local
whitening matrix. The price is an auxiliary Gaussian variable, not a new
physical gauge or fermion degree of freedom.

Use the entire original first Wilson block in the zero-centered note:
the staircase E, all 244 nonforest links and 80 normalized forest Haar
variables per cell, all fine and retained Majorana coordinates, the
original sources, the signed mass interval, the exact normalized 81-path
gauge kernel and the actual lifted fine Pfaffian. Work on the same coupled
real domain delta <= g^2, with all the other restrictions of that note.
In particular, for c=1/(30672 pi^2),

\[
 2c\,\mathbf 1\le H_0<32\,\mathbf1,\qquad
 H_0=\mathcal S''(0;\bar U).
 \tag{1}
\]

Let x=u/g denote the original rescaled nonforest Lie algebra coordinates,
not the whitened coordinates. The integration domain for every link is
the fixed ball |gx_e|<=2 pi, independently of the coarse background.
Its exact Jacobian is J(gx_e)/(16 pi^2). The fine link is still
E_e(bar U) exp(i g x_e dot sigma/2). The forest variables retain their
independent Haar measures. There are d=732 V_c real x coordinates.

Write B=T_N for the positive symmetric finite polynomial of equation
(8) of the zero-centered note; its complete local coarse dependence is
retained. Introduce a fixed positive number tau and define

\[
 C=B B^T+\tau\mathbf1,\qquad
 k_\tau(v)=(2\pi\tau)^{-1/2}\exp[-v^2/(2\tau)].
 \tag{2}
\]

This C is a *bosonic covariance in this note*, not the Majorana charge
conjugation matrix. Neither it nor B acts on spinor or adjoint fermion
indices. In particular B commutes with H_0, and

\[
 1/\sqrt{32}\le B\le (2c)^{-1/2}\mathbf1,\qquad C>0.
 \tag{3}
\]

The standard d-dimensional Gaussian measure d gamma(phi) is normalized.
The exact convolution identity is

\[
 \int d\gamma(\phi)\prod_{i=1}^d k_\tau(x_i-(B\phi)_i)
 = (2\pi)^{-d/2}(\det C)^{-1/2}
                  \exp[-x^T C^{-1}x/2].
 \tag{4}
\]

This follows by completing the full Gaussian square (see below), or by
the characteristic function of B phi plus independent variance-tau
Gaussian noise. It is an identity for every x, not a truncation of the
compact group integral.

For any integrable complete physical source polynomial F(x,Omega), (4)
therefore gives

\[
 \int_{\{|gx_e|\le2\pi\}}dx\,F(x,\Omega)
 = (2\pi)^{d/2}(\det C)^{1/2}
   \int d\gamma(\phi)\int_{\{|gx_e|\le2\pi\}} dx\,
   \prod_i k_\tau(x_i-(B\phi)_i)\,
   e^{x^TC^{-1}x/2}F(x,\Omega).
 \tag{5}
\]

This applies coefficientwise, before any original or retained source
is set to zero, including source saturation. In the physical integral F
contains the exact scalar density, every J(gx_e), and the full source
polynomial, with the original orbit variables. The constants g^d,
(16 pi^2)^(-244 V_c), the original normalized gauge-kernel constants,
3^(-6 V_c), and the exact Pfaffian and all original source normalization
factors stay as before. The new Gaussian determinant is exactly the
prefactor in (5), replacing the previous change-of-variables determinant
and standard Gaussian factor. It is not to be dropped or counted twice.
No division by an uncompensated physical Pfaffian is used.

The two integration domains in (5), the whole real phi space and the
fixed compact x balls, are now background independent. In particular a
hard cutoff on x or phi, if introduced subsequently, is independent of B.

## 2. Local analytic quadratic terms and a small residual

Set E_N=C H_0-1. By commutation and equation (9) of the zero-centered note,

\[
 \|E_N\|_{\rm row/column}\le
       2 B_H B_T\epsilon_N+\tau B_H,\qquad
 H_0-C^{-1}=H_0 E_N(1+E_N)^{-1}.
 \tag{6}
\]

Here the first bound may initially be read at real centers in the
matrix row/column norm of that note. For a fixed N all entries of E_N
have finite range and a fixed background ball, with a polynomial in N
bound on their cardinalities. To obtain a coefficient norm, assign
the *whole* such ball to each matrix entry. The number of entries in a
row, and of possible starting sites for a root in one such ball, grows
only polynomially in N. Thus the real bound in (6) is sufficient to
make the complete finite-support rooted and row/column residual norms
as small as desired: first take N sufficiently large, using the
exponential decrease of epsilon_N, then choose tau positive sufficiently
small. Choose the spatial support exponent small enough that the weight
of each finite ball is at most two. No claim of a depth-independent
choice follows from this argument.

For clarity, the background coefficient radius here really is positive.
The gauge Hessian at the staircase is a sum of fixed finite link words
and local normalized gauge-kernel derivatives. For each normalized
kernel denominator, the positive real Haar integral of its real
exponent is nonzero. If its exponent changes by an analytic coefficient
norm at most t uniformly over the integrating compact group, its
relative denominator changes by a coefficient norm at most e^t-1.
This follows by expanding the exponential ratio and using the original
positive normalized Haar density. Taking t<log(3/2) makes the inverse
and logarithm absolutely convergent. At fixed g the word perturbation
t tends uniformly to zero with the coarse and fine coordinate radii,
because all words have fixed finite length and real matrices are
unitary. Taking the fine derivatives at zero in a smaller polydisc
supplies a uniform coefficient bound for H_0; no complex probability
measure is introduced. The finite polynomials B, C and E_N then have
finite local analytic coefficient bounds. Shrinking the common radius
reduces their nonconstant coefficient sums to zero uniformly: at
radius s<=R the nonconstant sum is at most s/R times the full sum
at radius R. This applies to every row, column and finite support.
With a further shrink, the norm of E_N is less than one half at
positive radius and positive support exponent.

For (6) use the complete Neumann series. Products join their declared
supports at the summed coordinate, and the weighted row norm is
submultiplicative; the rooted bound for a product is the sum obtained
by locating the root in either factor. These are equations (3)–(4) of
[the finite-support inverse/logarithm lemma](../stage35_followup_20261124/sources/finite_support_inverse_logarithm.md).
It follows that C^{-1}=H_0 sum_{n>=0}(-E_N)^n has actual connected
coefficient supports and finite weighted rooted and row bounds, and
that its difference from H_0 is small in that norm when (6) is small.
The full determinant in (5) has a supported logarithm as well: apply
the cited inverse/logarithm lemma to the finite-range analytic C,
which is uniformly positive at real centers by (3) and remains
accretive in a smaller complex radius. Its finite support supplies the
lemma's length and coefficient hypotheses (g, N and tau fixed).
The positive real determinant fixes the logarithm branch.
This establishes genuine coarse dependence on each declared support,
not just endpoint decay.

## 3. A uniform analytic coefficient bound for the conditional kernels

At any allowed real center write B_0 for the real matrix. For a finite
set I of scalar x coordinates put v_i=x_i-(B_0 phi)_i. Let
a_ij be the absolute sum of all *nonconstant* Taylor coefficients of
B_ij, at radius s, with their Taylor powers included. Both row and
column sums of a can be made <=epsilon by shrinking s, uniformly in
volume. For the entire Gaussian factor on I its full coefficient sum
is bounded by

\[
 (2\pi\tau)^{-|I|/2}\exp\left[
       -\sum_{i\in I}v_i^2/(4\tau)
       +3\epsilon^2\sum_{j\in N(I)}\phi_j^2/(2\tau)\right].
 \tag{7}
\]

Here N(I) contains the complete finite B-row neighborhoods; the
background support includes their complete matrix-path balls. To
verify (7), let b_i=sum_j a_ij |phi_j|. The ratio to the real
conditional density has coefficient sum at most
exp(sum_i [|v_i| b_i/tau+b_i^2/(2tau)]). Use
|v_i| b_i<=v_i^2/4+b_i^2 and the row/column Schur bound
sum_{i in I} b_i^2<=epsilon^2 sum_{j in N(I)}phi_j^2.
All formal Taylor orders have been summed, not merely a finite
number of coarse derivatives.

In particular epsilon^2<=tau/12 leaves strictly positive Gaussian
decay in every auxiliary coordinate under d gamma. This bound allows
coefficientwise integration on any fixed measurable x domain. The
conditional kernels remain normalized over the full real x line at
complex B: the entire Gaussian integral with complex mean is constant,
as follows either by the Gaussian Taylor series or by shifting a
horizontal contour. Equation (7) supplies the relevant integrable
majorant at fixed phi. Disjoint groups of local factors factor exactly
under the normalized auxiliary reference when their enlarged x and phi
supports (including all B-row neighborhoods) are disjoint. This follows
by integrating all unused x coordinates to one and then using the
product phi Gaussian. It does not assert independence of factors whose
enlarged supports intersect, and it does not identify the physical
density with this reference.

A concrete good-region normalization estimate also follows. Let I
be the 732 coordinates of a complete x cell, assume the conditional
real mean on I has norm at most R/2, and integrate only over
||x_I||>R. Equation (7) and the triangle inequality give

\[
 \int_{\|x_I\|>R}
     \|\prod_{i\in I}k_\tau(x_i-(B\phi)_i)\|_s\,dx_I
 \le 2^{732}\exp\left[-R^2/(32\tau)
              +3\epsilon^2\|\phi_{N(I)}\|^2/(2\tau)\right].
 \tag{8}
\]

Indeed ||v_I||>R/2, split its Gaussian exponent into two equal parts,
and integrate the remaining exp(-||v_I||^2/(8 tau)).
For fixed bounded neighboring phi, choose R large and then s small.
The local mass of the complementary fixed x ball has an analytic
inverse and logarithm, because its difference from one has norm less
than one. On a uniformly good phi neighborhood the real mean bound
is ensured by the finite row bound of B and a sufficiently large
R. This is an exact conditional local normalization, not an assumed
independent product measure for the x cells.

## 4. Full relative scalar stability on fixed-domain zero extensions

Put M=B_0^T C_0^{-1}, K=1+B_0^T B_0/tau. Completion of the square gives
the exact identity

\[
 \frac12\|\phi\|^2+\frac1{2\tau}\|x-B_0\phi\|^2
               -\frac12 x^T C_0^{-1}x
       =\frac12(\phi-Mx)^T K(\phi-Mx).
 \tag{9}
\]

Its determinant check is det(K) tau^d=det(C_0), which also gives
(4) including its normalization. Since B_0 is positive with the lower
bound (3), K>=1 and ||M||<=sqrt(32).

Use the real inequality (11) in the zero-centered note, for every real
compact fine configuration. Let L=F+124416, with F the force constant
of that note. The complete physical scalar relative action, including
the actual lifted fine Pfaffian, satisfies

\[
 [\mathcal H(gx)-\mathcal H(0)]/g^2
 \ge c\|x\|^2-Lg\sum_i |x_i|.
 \tag{10}
\]

If x and phi are supported on a set Gamma of complete cells, the
last term costs at most c||x||^2/2+366 L^2 g^2 |Gamma|/c.
Also ||phi||^2<=2||phi-Mx||^2+64||x||^2. Combining with (9) gives

\[
 \frac12\|\phi\|^2+\frac1{2\tau}\|x-B_0\phi\|^2
  -\frac12x^TC_0^{-1}x+
       [\mathcal H(gx)-\mathcal H(0)]/g^2
 \ge \kappa(\|x\|^2+\|\phi\|^2)
           -366 L^2g^2|\Gamma|/c,\quad
 \kappa=c/130.
 \tag{11}
\]

The square and every covariance entry on the left are taken on the
whole torus with x and phi zero outside Gamma. In particular terms
in rows outside Gamma reached by B phi are retained. They cannot be
dropped just because those x coordinates are fixed to zero. The
normalizing constants of a zero-extension integral below are for
the integrated coordinates, not a product of constants over the
exterior volume. The unused *quadratic exponents* still stay in (11).
Equation (11) is a zero-extension stability estimate, not yet an
estimate for arbitrary exterior boundary values.

## 5. Analytic strong-collar coefficient integral

For fixed N and tau, shrink the positive coarse radius further so
the absolute nonconstant coefficient row/column bounds for B and
C^{-1} are at most epsilon_B and epsilon_C, respectively. For the
change of the quadratic exponent in (11) its complete nonconstant
coefficient norm is bounded by

\[
 \left[\frac{\epsilon_B((2c)^{-1/2}+1)}{\tau}
       +\frac{\epsilon_B^2}{2\tau}
       +\frac{\epsilon_C}{2}\right](\|x\|^2+\|\phi\|^2).
 \tag{12}
\]

Expand the square with transposes (not complex conjugation), and use
the coefficient Schur bound, (3), and the elementary inequality
||x||||phi||<=(||x||^2+||phi||^2)/2.
The bracket can be made <=kappa/2 at strictly positive radius.
This argument is why the introduction of noise is useful: complex
B is allowed to multiply arbitrarily large phi only in a quadratic
exponent. No complex B is put into the fine group exponential,
which could invalidate domination on unbounded phi.

The other relative scalar potential has a finite analytic coefficient
bound of the form A_g |Gamma| for its nonconstant coarse coefficients,
at a sufficiently small radius and fixed g. Here is the support
justification. Each original gauge action or normalized kernel is an
analytic finite word as in section 2, now with fixed real exp(i g x/2)
multipliers. They are unitary for every real x in the compact domain,
so the complex word bound and the local denominator ratio bound are
uniform in x. In the relative subtraction at x=0, all atoms not touching
changed fine links cancel identically. Each changed fine link meets
only finitely many such terms. The scalar fine Pfaffian logarithm
has the complete supported compact analytic atom norm of
[global_compact_inverse_logarithm.md](../stage40_followup_20261124/compact/global_compact_inverse_logarithm.md).
Compose its coarse staircase link factors with the fixed real
exponentials. Right exponential coordinates at the real fine center
are then conjugated by fixed compact matrices (bounded adjoint
coordinate norm); reducing the common radius by a fixed factor
keeps their complete coefficient sum inside the existing radius.
For inverse staircase factors the same statement uses their inverse
word and compact conjugation. The difference at x=0 retains only
atoms meeting changed links; sum their rooted norm, paying the fixed
staircase support enlargement. This gives A_g independently of
exterior volume. The same reasoning for all source/contact atom
coefficients is valid at their existing positive source radii.
No uniformity as g tends to zero of the radius or A_g is asserted.

Let an actual finite collar carry a complete even coefficient
decoration whose full retained/original-source norm, including the
coarse Taylor norm, is bounded by exp(A_src |Gamma|). This is the
form of the source bounds already proved for the first block in
[global_compact_interaction_algebra.md](../stage40_followup_20261124/extraction/global_compact_interaction_algebra.md)
and the [complete strong compensator](../stage40_locality_20261124/compensator/complete_strong_source_bound.md)
for its stated reference and assigned collar, with its genuine
support cost included. The present theorem is conditional on the
decoration bound for the particular complete decoration; it does not
multiply separately integrated collars as though they were independent.
Do not replace an arbitrary extensive source family by this local bound.

In the zero-extension evaluation, include all relative scalar atoms
meeting the changed links, all quadratic rows (9), the exact
source decoration just specified, and the fixed original Haar
factors J(gx_e) 1_{|gx_e|<=2pi}. The latter are independent of coarse
increments and have norm at most one. With the natural Gaussian
normalizations for each of the d_Gamma=732|Gamma| integrated x and
phi coordinates, (11)–(12) and submultiplicativity bound the entire
coefficient integrand by

\[
 (2\pi)^{-d_\Gamma}( \tau)^{-d_\Gamma/2}
 \exp\left[-\frac{\kappa}{2}(\|x\|^2+\|\phi\|^2)
   +(366L^2g^2/c+A_g+A_{\rm src})|\Gamma|\right].
 \tag{13}
\]

This is a statement about the complete absolute coefficient sum in
coarse variables and all specified source radii. It uses the actual
real physical scalar density in (10), not the source-free mean action
as a substitute for the separate full source norm.

In particular impose any fixed collection D of bad cells within Gamma,
with max(||x_cell||,||phi_cell||)>r on each of them. Neither this set
nor the compact x domain moves with the coarse background.
Since the squared norm sum is at least r^2|D|, split the Gaussian
in (13) into two equal halves and integrate over all remaining real
coordinates. The resulting exact sufficient bound is

\[
 \boxed{\displaystyle
  \|\text{zero-extended decorated collar integral on D}\|_s
  \le
  \left[(2/(\kappa\sqrt\tau))^{732}
    \exp(366L^2g^2/c+A_g+A_{\rm src})\right]^{|\Gamma|}
    e^{-\kappa r^2|D|/4}.}
 \tag{14}
\]

The integral of exp(-kappa(||x||^2+||phi||^2)/4) is
(4 pi/kappa)^{d_Gamma}; this gives exactly the power displayed.
For a fixed collar enlargement |Gamma|<=n|D|, any desired small
bound e^{-t|D|} follows if

\[
 \kappa r^2/4\ge
 t+n[732\log(2/(\kappa\sqrt\tau))
                +366L^2g^2/c+A_g+A_{\rm src}].
 \tag{15}
\]

All finite hard domains in (14) are fixed, so dominated coefficientwise
integration proves actual local analytic coefficients, not just a
real supremum or the response of a frozen background. If an inverse
or Pfaffian atom extends outside the collar, the full assigned atom
support must be kept; (14) is not a truncation or a claim that such
atoms only depend on Gamma. Equations (7), (8), (14) give useful inputs
to the remaining analytic joining argument.

## 6. Finite exact checks and scope

Run:

    python3 -I -B n1/research/stage40_fixed_domain_20261124/verify_fixed_domain.py

The author ran this program locally using Python's standard library
with exact rational arithmetic. It checks 30 matrix identities,
14,742 full test-vector completions of (9), and 96 exact Taylor
coefficient majorant inequalities. It includes 2, 3 and 4 dimensional
non-diagonal positive rational controls, two positive noise variances,
the Gaussian determinant/conditional inverse and residual identities.
The certificate records the exact outputs. These finite tests do not
establish any analytic estimate or physical Ward identity.

The new result resolves the moving-domain issue *for the augmented
integral and its zero-extension bounds*. It does not yet prove that
the actual connected bad-block decomposition of (5) has the desired
uniform rooted norm. In particular, its conditional x kernels overlap
through phi supports; one must preserve every crossing kernel,
including their normalizers, and compare the actual mixed collar
integrals with (14) or prove another relative estimate for arbitrary
good exterior values. A proof must also select r, N, tau, the spatial
exponent and g in a noncircular order: (15) by itself is not such a
selection, since the residual and geometry costs depend on N and tau
and the smallness bounds depend on r. There is no later-depth scalar
reference stability or scale accumulation theorem in this packet.
The analytic covariant extraction in PR 45 still requires the full
connected joint output and running coefficients.

**Score:** C12 and C13 remain partial; no new credit. The reviewed
Wilson–Majorana baseline remains 36/100. The 40-point goal is not
established. Separate scope review and the connected conditional
kernel/rough-block theorem are the next requirements. Do not close
Issue 27 or update the milestone ledger on these partial results.
