# The complete physical clover current is nonzero at every admitted finite coupling

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.  
Task: original Wilson B08, Issue 149 under Issues 104 and 15.  
Scientific parent: `ed2bcc35a92203f9da1ea5862642689017b81e69`, PR 166.  
Exact imported source bytes and their earlier commits are recorded in
`source_registry.json`.

## Statement and distinction from the earlier results

Keep the original compact SU(2) Wilson action, one adjoint Majorana field,
periodic gauge and spatial spin, antiperiodic temporal spin, the complete
four-component clover spinor \(\chi=\chi^E+\chi^B\), its spatially
summed sink and original point probe. For

\[
3\mid N,\qquad N\ge12,\qquad \beta=4/g^2>0,\qquad |m|\le1/2592,
\tag{1}
\]

the complete two-step marked operator \(T_\chi\) is nonzero on the
original physical Hilbert space. Every one of its original spinor output
rows is nonzero. At every integer \(4\le t\le N-4\),

\[
\boxed{c_2(t)>|c_1(t)|,\qquad c_2(t)^2-c_1(t)^2>0.}
\tag{2}
\]

In particular the normalized complete-current columns used in the
preceding physical response theorem have a strictly positive denominator
throughout (1). This result supplies neither a uniform lower bound on
that denominator nor nonvanishing of the mixed Ward determinant
\(c_1\tau_2-c_2\tau_1\). It does not exclude the nonzero equality cases
of the earlier discrete Wronskian theorem.

The older compact weak-coupling theorem already supplies nonzero
determinants on coupling intervals that depend on the fixed period.
The old transfer theorem supplies injectivity of the unmarked transfer.
Neither statement proves nonvanishing of this complete marked current
at every finite coupling. The failed `strictness_attempt.md` correctly
leaves the magnetic/electric cancellation unresolved in its attempted
energy-gap argument. The proof below instead uses the exact full-source
kernel and a commutator with an ordinary gauge-invariant multiplication.
All terms of the physical current remain in that kernel.

## 1. The complete coherent source map is injective

Use \(F_\kappa[\mathcal O]\), \(F_\kappa\), \(K\), \(M_g\) and
\(\kappa=1/[2(m+4)]\) with exactly the meanings in the pinned source
theorem and full-current Wronskian proof. In particular
\(M_g=(vF_\kappa)^{1/2}\), where v is the spatial Wilson weight.
Every occurrence of \(F_\kappa[\lambda]\) below means the exact coherent
polynomial with the original canonical field equal to
\(\sqrt{2\kappa}\) times the hopping field, exactly as in equation (8)
of the pinned Wronskian proof. The original source normalization is
therefore retained inside the complete map.

At each complete spatial gauge configuration, the map from every
Grassmann polynomial on a slice to the full Fock operator is a linear
isomorphism. Here is an elementary proof that also covers all contacts.
The finite coherent outer product in the source theorem has one matrix
entry for every ordered monomial obtained by choosing independently
which coherent ket variables and which coherent bra variables occur.
Its coefficients are nonzero powers of \(\sqrt{2\kappa}\), with
the prescribed Grassmann ordering signs. Berezin integration pairs each
such monomial with its unique complementary monomial. Thus the map
without the exponential in the coherent integral is bijective. The
actual exponential multiplying the source has constant term one and
an inverse given by the exponential with the opposite exponent, both
finite Grassmann polynomials. Multiplication by it is an invertible
linear map on the complete Grassmann algebra. Their composition is
the asserted isomorphism.

This argument uses all \(12N^3\) original Grassmann variables and all
\(2^{6N^3}\) canonical Fock states. It is not a factorization of the
interacting density into modes. In particular a nonzero full linear
spinor source has a nonzero full source operator, regardless of the
pairing terms in the density. Invertibility is asserted for this finite
source map, not for a spacetime Majorana matrix on an individual field.

## 2. Exact placement of the two electric halves

The complete two-step source kernel is equation (8) of the earlier
Wronskian proof. Its scalar factor is \((2\kappa)^{-12N^3}\); its
outer factors are the unchanged \(M_g\). The two ordinary temporal
convolutions are K, with the full coherent insertion at their common
spatial slice.

Recall the skew derivative \(D_i^j=L_e^j+R_b^j\) of the exact temporal
clover theorem. The bonds e and b are respectively outgoing and incoming
at the current's spatial site in direction i. The color generator is
\(T_j=-i\sigma_j/2\). Derivatives on different site occurrences are
understood in their original based color frames. K commutes with these
left and right derivatives; the canonical fermion variables do also.

For the outgoing bond, differentiating the future Wilson kernel in its
central-slice argument gives \(+\beta q^j/2\) times the kernel;
differentiating the past kernel in its central-slice argument gives
\(-\beta q^j/2\) times that kernel. The incoming bond has the same
two signs in its right frame. The original clover coefficient is half
the sum of all four q terms. Consequently its complete two-step
insertion, before integrating the common slice, is exactly the difference
of the future and past kernel derivatives divided by beta.

Integrate the latter derivative by parts on the full compact Haar
space. A skew derivative has zero divergence. For an arbitrary complete
middle source matrix, this gives the exact first-order expression

\[
\frac1\beta\left[D_i^j\bigl(vF_\kappa[\mathcal O]\bigr)
                 +2vF_\kappa[\mathcal O]D_i^j\right]
=\frac1\beta
 \left\{D_i^j,vF_\kappa[\mathcal O]\right\}.
\tag{3}
\]

In the first term of the left side the derivative acts on the entire
matrix-valued coefficient. Braces on the right mean the sum of the two
ordered compositions. Thus the derivative of v, the derivative of the
complete fermion density and every source-row derivative remain.
Equation (3) is also the two-step embedding of equation (1) of the
original temporal-clover theorem. Its algebra requires beta positive;
the older restriction \(g\le1\) was used for estimates, not for this
kernel identity.

Linearity, the three electric Clifford matrices and all magnetic planes
now give the complete original marked spinor operator:

\[
\boxed{\begin{aligned}
T_\chi={}&(2\kappa)^{-12N^3}M_gK
\Bigg[
 vF_\kappa\!\left[\sum_x\chi^B(x)\right]\\
&\quad+
 \frac1\beta\sum_{x,\,i\,\mathrm{spatial},\,j\,\mathrm{color}}
 \gamma_0\gamma_i
 \left\{D_i^j,vF_\kappa[\lambda^j(x)]\right\}
\Bigg]KM_g .
\end{aligned}}
\tag{4}
\]

The sums in (4) are the complete original spatial sum and all three
directions and colors. \(F_\kappa[\lambda^j(x)]\) retains its full
Majorana spinor output; its annihilation and creation rows have their
original different orderings. No spinor block is discarded. The
magnetic term is the full sum of its original four leaves in each
spatial plane. Formula (4) is an equality for the original complete
current, including the differentiated coefficient in (3).

## 3. Removing the smoothing factors does not require a transfer inverse

At each finite regulator, \(M_g\) and its inverse are bounded smooth
matrix multiplications. This follows from strict positivity and
continuity of \(vF_\kappa\) on the compact spatial link space.
They preserve the physical space. K is selfadjoint and injective:
every character coefficient of the positive-beta Wilson kernel is
strictly positive, as proved in the pinned source theorem. Its kernel
is smooth on the complete compact link manifold, so K maps square
integrable functions into smooth functions. It is also equivariant
under the original site gauge action.

The middle expression in square brackets in (4) is a first-order
differential expression with smooth matrix coefficients. Its formal
adjoint is defined on smooth functions by Haar integration by parts.
Both expressions preserve smooth physical functions, since all color
indices are contracted in the original covariant frames. Formula (4)
defines the same bounded marked kernel as the original compact integral.

Suppose one original spinor row of \(T_\chi\) vanished on the physical
space. Bounded invertibility of \(M_g\) would make the corresponding
row of K times the middle expression times K vanish. For every physical
square integrable input, its image under K is smooth. Injectivity of
the left K would therefore make the middle expression vanish on that
image. Pair with an arbitrary smooth physical test function and move
the middle expression to its formal adjoint. Selfadjointness and
injectivity of K then imply that this adjoint vanishes on every smooth
physical test function. A second integration by parts shows that the
original middle expression vanishes on every smooth physical function.

This uses injectivity only. No inverse transfer power is applied to a
physical vector, and no spectral approximation is introduced. In
particular, vanishing of an actual bounded marked strip would force
vanishing of the commutator of its middle expression with every smooth
gauge-invariant scalar multiplication f.

## 4. A full-spinor physical commutator that cannot vanish

Use f for the scalar gauge-invariant test, as in the original Ward
identity. The full magnetic multiplication and the coefficient-derivative
terms in (3) commute with f. Taking the commutator of the complete middle
expression in (4), rather than modifying that expression, gives

\[
\boxed{
\frac{2v}{\beta}\,
 F_\kappa\!\left[
  \sum_{x,\,i\,\mathrm{spatial},\,j\,\mathrm{color}}
       \gamma_0\gamma_i(D_i^j f)\lambda^j(x)
 \right].}
\tag{5}
\]

The factor two comes from the derivative on each side in (3). Formula
(5) retains the complete coherent map and every site coefficient.

Take f to be half the fundamental trace of the plaquette based at the
spatial origin in plane (1,2). Consider the following complete spatial
configuration. The outgoing direction-1 link at the origin is
\(i\sigma_3\); the outgoing direction-1 link at the site two steps in
direction 3 is \(i\sigma_1\); every other spatial link is the identity.
The two displayed plaquettes in plane (1,2) are disjoint. At the origin,
the incoming direction-1 and direction-2 bonds do not occur in the first
plaquette. Differentiating that original ordered plaquette gives

\[
D_1^3f=\frac12\operatorname{tr}
       [(-i\sigma_3/2)(i\sigma_3)]=\frac12,
\qquad
D_2^3f=-\frac12,
\qquad D_3^3f=0.
\tag{6}
\]

For colors 1 and 2 these derivatives at the origin vanish. Other
vertices of the same plaquette retain their own coefficients in (5);
their Majorana variables are distinct from those at the origin.
The full four-spinor coefficient of the origin's color-3 Majorana
variable is therefore

\[
\frac{\gamma_0\gamma_1-\gamma_0\gamma_2}{2},
\qquad
\left(\frac{\gamma_0\gamma_1-\gamma_0\gamma_2}{2}\right)^\dagger
\left(\frac{\gamma_0\gamma_1-\gamma_0\gamma_2}{2}\right)
=\frac12 I_4.
\tag{7}
\]

This is the full Clifford product. Every original output row has a
nonzero linear source coefficient. The source-map isomorphism in
Section 1 proves that every corresponding row of (5) is a nonzero
Fock multiplication at this configuration, for every admitted mass.
The factors \(2v/\beta\) are strictly positive.

It remains to establish that this multiplication is nonzero on the
physical space, not merely on unrestricted colored functions. Remove
the two displayed nonidentity links from the spatial graph. The
remaining identity-link graph is connected and has a spanning tree.
A site gauge transformation fixing the configuration is constant along
that tree; the two omitted links require its common value to commute
with both \(i\sigma_3\) and \(i\sigma_1\). Their common SU(2)
commutant is exactly the center. This center acts trivially on the
original adjoint fermion Fock space.

For completeness, arbitrary Fock values at this configuration extend
to smooth physical sections in a neighborhood. Transport color frames
along the identity-link spanning tree. The imaginary axes of the two
based loop holonomies are linearly independent in a neighborhood of the
displayed configuration. Normalize the first axis and the cross product
of the two axes, and complete their oriented frame by a second cross
product. These are smooth operations there. Transport that
frame to every site along the tree and use its adjoint Fock action to
carry any prescribed Fock vector. Multiplying by a smooth invariant
function supported in this neighborhood gives a smooth physical
section. The two possible SU(2) lifts of each frame agree on all
adjoint Fock states. The construction retains the original gauge
integration and all states; it constructs test vectors only.

A nonzero finite Fock matrix has a vector on which it is nonzero.
Choose that value for the physical section. By continuity its image
under (5) is nonzero on an open set of positive Haar measure. Thus
each original spinor row of (5) is nonzero as a multiplication on the
physical Hilbert space. Section 3 now contradicts vanishing of the
corresponding row of \(T_\chi\). This proves full physical faithfulness
of the current in (1).

## 5. Strict thermal positivity, with both orientations retained

Use the complete physical spectral coefficients \(a_j,b_j,E_j\) and
\(h=N/2-t\) already defined in the earlier Wronskian theorem. Its
coherent adjoint identity and exact original two-step trace prove

\[
c_1(t)=\sum_j a_j\sinh(hE_j),\qquad
c_2(t)=\sum_j b_j\cosh(hE_j),\qquad
b_j\ge|a_j|,\quad E_j\ge0.
\tag{8}
\]

All equal-energy terms and both orientations of every unequal-energy
transition are included. Every physical transfer eigenvalue is positive.
Nonvanishing of \(T_\chi\) therefore implies that at least one complete
squared matrix-element coefficient \(b_j\) is strictly positive.
All its energies are finite. Absolute convergence of the full traces
and the elementary identity \(\cosh u-|\sinh u|=e^{-|u|}\) give

\[
\boxed{
c_2(t)-|c_1(t)|
\ge\sum_j b_j e^{-|N/2-t|E_j}>0.}
\tag{9}
\]

This proves (2). It also directly proves both strict readouts
\(c_2+c_1>0\) and \(c_2-c_1>0\). In (7) all original output rows,
including both signs of the original \(\gamma_0\) readout, already
have a physical witness. Equation (9) gives the additional thermal
reason: even a saturated individual transition contributes positively
to both readouts once its reverse orientation is retained.

At a fixed N, continuity implies positive minima of the quantities in
(2) on each compact beta/mass subset of (1). This assertion supplies no
numerical minimum and no uniformity as N grows or beta tends to infinity.
The original coupling-dependent magnitude, the original
\(g^4N^{-9}\) determinant signal scale and the missing determinant
conditioning are unchanged.

## 6. Verification and remaining limitations

The author executed all **46 named exact checks**, including the 11
immutable source-byte checks. The accompanying checker verifies the four temporal derivative
signs in all three color directions, the full Clifford identity (7),
the noncommuting-loop stabilizer witness, the complete six-mode source
map on all 64 Fock states in its stated rational fixture, the
two-sided differential commutator, and the strict two-orientation scalar
identity. All arithmetic in these fixtures is exact over rational real
and imaginary coefficients or symbolic polynomial expressions. Its
finite matrices do not replace the analytic full-Haar,
Gauss-invariant-section, smoothing or arbitrary-volume arguments above.

No inference of strict Wronskian or mixed determinant follows from
(9). The earlier complete 64-state counterexample already has
\(c_2>|c_1|\) while its Wronskian and Ward determinant vanish. Nor
does this theorem control how fast the positive current normalization
can decrease along a simultaneous interacting trajectory. The finite
normalized response columns are defined everywhere in (1); their
previous estimates retain all explicitly stated volume and signal
losses. Separate internal AI review is required before acceptance.
