# Which part of the tuned primitive reaches one unit of index?

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Use the conventions and tree of [the cubic contact](cubic-link.md).
Independent review pending.

We relate the actual tuned lattice insertion in
[the source comparison](square-source.md) to the one-link calculation.
At finite spacing the vacuum shell reading needs two sectors. In
the sector with four excess negative modes the **entire** insertion
after the angular projection is a multiple of that one cubic. This
holds for arbitrary tuning coefficients, even power divergent ones.
There is a separate zero-index reading. Both statements concern the
vacuum measurement. On adding spectators there are additional terms.

## 1. The vacuum experiment

Take the hypercubic physical torus with four AP signs and the
unmodified links and vacuum denominator. In a chart around the origin
use a smooth radial center test $f$ of integral one and a radial
plateau whose derivative is separated from the test. Use the lattice
current flux $J(e)$ of the negative-charge supercurrent with positive
spin parameter $e$. Use the combination of the one-letter currents
of [Supercurrent §3](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md)
with its normalization and the profile sign of
[Symmetry (1)](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
These are linear in a negative gluino and covariant under the proper
lifted signed permutations. Denote the two columns by $J_i$.

Let $A_N(f)$ be any linear combination, in the **centered letter**
convention, of the bare stencils (4) of
[Fields §1](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md)
and their profile derivatives, with total dimension at most $11/2$
and charge one modulo four. Coefficients include all scale factors
and field-order conversions. The bare stencils have no path
indicators. In particular the assertion applies to the corresponding
common-schedule lift of (5) of the source comparison at each fixed
$l$. This uses the polynomial stencils at birth and
[filtered charge equivariance](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md).
One may take the charge projection of the lift. Contact subtractions
between the shell and the interior are zero by separation. Choose the
spacing small enough that even the bare letter sites are disjoint.

Let $\omega_k$ have the convention of [signed extraction](signed-charge.md),
so $\nu=4k$. For the desired component $e$ put
\[
 B_0=\omega_0\big(J(e) A_N^{(+1)}(f)\big),\qquad
 L_N=\tfrac12\sum_{i,x} f(a_N x)\,
              \omega_{-1}\big(J_i x_{2,i}(x)\big),                  \tag{1}
\]
where superscripts are **integer** charges of centered letters and
the $x_{2,i}$ on the right are the ordinary cubic polynomials of
[cubic-link §1](cubic-link.md). All quadrature factors on the
interior are absorbed into its coefficients. In particular no extra
$a_N^4$ is placed in $L_N$. There is a computable coefficient $c_N$
such that the exact full vacuum reading is
\[
             \omega(J(e) A_N(f))= B_0+c_N L_N .                       \tag{2}
\]
The coefficient is a linear functional of the bare interior column
and the chosen spin parameter. It does not require division by a
correlation function.

Indeed there are at most three gluinos. The only charges are $+1$
and $-3$, so the anomaly selects exactly the indicated sectors.
Use the centered prescription on both factors for the selection.
The contraction across the factors vanishes by separation. In
$\nu=-4$ even the internal deletions are too short to contribute,
and extra zero modes give zero. This gives the ordinary four-row
polynomial in (1). In $\nu=0$ keep all internal deletions.

## 2. One tensor on the actual finite group

The $-3$ column has exactly three negative slots and no curvature
slot. There is room for at most one centered difference or one
derivative of $f$. Color invariance gives $\varepsilon_{abc}$.
The undifferentiated letters are symmetric in spin by the two
antisymmetries. Thus for spin representations $S_\pm$ and vector
$V=S_+\otimes S_-$, the three coefficient tests for a scalar with
the current parameter are, up to duals,
\[
 \begin{array}{c|c|c}
 &\text{representation}&\text{multiplicity of invariants}\\ \hline
 \text{no derivative}& S_+\otimes{\rm Sym}^3 S_-&0\\
 \text{derivative of profile}& S_+\otimes V\otimes{\rm Sym}^3 S_-&0\\
 \text{derivative of a slot}& S_+\otimes V\otimes
             {\rm Sym}^2 S_-\otimes S_-&1 .
 \end{array}                                                       \tag{3}
\]
Only one slot needs to be considered in the last line since one
can reorder the color and odd indices together. These counts hold
already for the spin lifts of the 192 proper signed permutations.

For a proof identify the vector representation with the quaternions.
Left and right multiplication by quaternion units give independent
quaternion groups of order eight inside the lift. The first line
vanishes by the element $(-1,1)$. In the other two lines the positive
factor $S_+^{\otimes2}$ must use its antisymmetric invariant since
the quaternion group acts irreducibly. The diagonal lifts of signed
permutations of the three imaginary axes preserving their orientation
then act on the remaining negative tensor. For a profile derivative
the negative spins are $1,2$. For a slot derivative they are
$0,1,1,2$. Spin one has no invariant under these rotations. Spin
two is the traceless symmetric matrix representation, in which
the diagonal sign changes force a diagonal matrix and the cyclic
permutation forces equality of the three entries. Only the spin-zero
line remains. It is invariant under the whole spin group, proving
(3). This argument uses the same finite group as the
[weight-$9/2$ comparison](../overlap_adjoint_20261205/np-odd-weight9half-finite-hypercubic-charge-block-separation-dec27.md).

The tensor of $\tfrac12\sum_i e_i\otimes x_{2,i}$ realizes this
line. The conjugate Clifford coefficients in $p_{\alpha\mu i}$
are the dual intertwiner to the spin map in the link velocity.
The pairing of two symmetric negative spin pairs is by two alternating
forms. Both are invariant, and the polynomial is nonzero by (1) of
the link calculation. These assertions refer to the coefficient
before evaluating any integral. To find $c_N$ average
$e\otimes A_N^{(-3)}$ over the lifted proper lattice group, including
the vector indices of derivatives. Read the ratio of any one
nonzero component of the reference tensor in the last line of (3),
in common ordinary letter units. The average leaves the vacuum
reading unchanged by the symmetry of the regulator, index and radial
profiles. This proves (2). There is no assumption about restoration
of continuous rotations at this cutoff.

## 3. Combined subtraction with the original density

Write $n_{\rm lat}$ for the number of sites, $s_f=\sum_x f(a_Nx)$,
and set
\[
 D_N=\frac{1}{n_{\rm lat}}\omega_{-1}
                          \left(\sum_x M_x^2-\mathcal G\right),
 \qquad
 E_N=\frac12\sum_{i,x} f(a_Nx)\int R_{i,x}x_{2,i}(x).
\]
Use the actual $J_i$ in each density defect and an interior variation
constant on the stencil in its chart, as in [Ward (2)](ward-density.md).
The ordinary quartic $W_x$ is periodic with the AP continuation and
has a translation-independent reading. Thus (2) of the link calculation
and the finite Ward identity give
\[
               L_N=g_{\rm bare}^2 s_f D_N+E_N .                       \tag{4}
\]
This use of translation invariance is only on the local quartic.
The current and the entire shell defect need not be invariant under
translation of the interior alone. The rough symmetric-difference
error is controlled in absolute value by (3) of the link calculation.

Use $P_{l,N}(f)$ for the measured separated pair of the source
comparison with the two pure mass representatives. In the same
vacuum units the regulated product minus the measured variation is
therefore exactly
\[
 \boxed{\quad
 \omega_{-1}(P_{l,N}(f))- B_0
                - c_N\big(g_{\rm bare}^2 s_f D_N+E_N\big).\quad}        \tag{5}
\]
Any common subtraction cancels. No division by $c_N$ is required,
and we have no lower bound on it. With the hypotheses and the
particular tuned source in the source comparison, the ordered
limits of (5) give $\xi$. This conclusion concerns the **sum**.
Even a divergent change of representative in the charge $+1$
column must be included in $B_0$. Omitting the latter on the
grounds that it has zero index would in general change the answer.
Matching a continuum collective-coordinate prescription, determining
the independent scalar amplitude and controlling the analytic assumptions
of the field construction remain open.

The exact character sums for both chiralities can be checked with
`python3 -I -B -W error test_np_hypercubic.py`. With $u,v$ the two
triplet traces and $v_2$ the corresponding spin-two trace on the
negative side, the two derivative characters are
$(1+u)(v+v_2)$ and $(1+u)v(1+v)$, respectively. Their sums on the
192 elements are $0$ and $192$.
