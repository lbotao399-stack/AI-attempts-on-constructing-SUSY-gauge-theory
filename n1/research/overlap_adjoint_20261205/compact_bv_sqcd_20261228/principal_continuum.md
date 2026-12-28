# The physical sequence without a prescribed vacuum

We combine [the principal BV theorem](principal_bv.md), [the normal spinor calculation](principal_spinors.md) and, where stated, the conditional pure-gauge construction. There are two conclusions of different status.

* For **either** vertex and every compact group at fixed box and couplings, first take the unpinned soft limit. Then in the ordinary infinite-volume continuum scaling of the **neutral** modes we obtain $m=n-k$ free chiral multiplets, including the weak quantum master equation on the original elementary field/antifield tests below. This is independent of the residual gauge dynamics. It includes a diagonal selection using the undivided finite integrals.
* For [the projected vertex](principal_filter.md) and a simply connected simple principal stabilizer $H$, the pure $H$ construction under its stated prior hypotheses gives a simultaneous **interacting color sector**. For $SU(d)$ with $f$ pairs, $1\le f\le d-2$, this gives $SU(d-f)$ with $f^2$ free neutral chirals in the projected sequence. No externally chosen orbit or symmetry-breaking pin is used. The sign weight on the original larger group is still used at each finite step. The conclusion does not identify a continuum theory with light interacting quarks.

## 1. Centering and continuum fields

The chart field $v$ in [Principal BV (2)](principal_bv.md) has $v_0=0$. Put
$$
           v'_x=v_x-V^{-1}\sum_y v_y .
$$
On the orthogonal complement of constants this has scalar covariance the inverse of the ordinary periodic graph Laplacian, by the change of variables from root differences. Its BV variation is the centered version of $f_x$ in that equation. This is an actual linear change of the independent coordinates with the dual change of scalar antifields. In particular a local field at the reference site will not be subtracted from every physical expectation.

Write $a$ for the spacing and $L=na$ for the physical period, with even side length $n$, $a\to0$ and $L\to\infty$. The use of $n$ for a side length in this section is separate from the representation dimension above. Use
$$
      u=v'/a,\qquad \Psi=p/(\sqrt2 a^{3/2}),\quad
      \Xi=\xi/(\sqrt2 a^{3/2}),\qquad
      z=\zeta/\sqrt{2a},\quad \tau=\theta/a .                       \tag{1}
$$
Physical fields are smeared by $a^4$ sums against compactly supported smooth functions in the interior growing box, away from the cuts. Prescribe physical field antifields by the **same pairing** with physical variations. For instance
$$
         p^*_{\rm lat}=a^{5/2}\Psi^*/\sqrt2,\qquad
         (v')^*_{\rm lat}=a^3\big(u^*-\operatorname{avg}u^*\big).
$$
Ghost duals use the inverse finite-dimensional change. Smears can contain any fixed number of physical central differences, applied by summation by parts. All assertions about field powers here use products of independently smeared linear fields. The global ghosts are the constant profile on the fundamental domain with the prescribed continuation. The neutral result also applies for the coefficient convergence with smooth local profiles, on retaining the corresponding nonzero local Ward variations.

Uniformly in the normal frame, the smooth-field limit is
$$
          R_u=(-\partial^2)^{-1},\qquad
          R_\Psi=\slashed\partial^{-1}C^{-1},\qquad
          \Xi=0 .                                                  \tag{2}
$$
The notation on the spinors means inverse skew forms with the ordering of [Two spinors](principal_spinors.md). To see this, the scalar multiplier at physical momentum $p$ is $a^2/(4\sum_\mu\sin^2(ap_\mu/2))$ off the zero mode. It is bounded by $C/|p|^2$ throughout the centered zone. The zero-mode exclusion is harmless by the shell sum $C r^2$ for $0<|p|<r$. Ordinary convergence off zero and the rapid tails of the smears prove the assertion. For the spinors use [Two spinors (2), (4)–(6)](principal_spinors.md) with the additional factor $1/2$ from (1). Terms with $B$ are contact multipliers of size $O(a)$, and $aJ_NK$ tends to zero on the chosen smears, including the bounds at **every** nonzero corner. This proves also the $\Xi$ claim and all mixed products by Wick expansion. It would give a different answer for some sign-modulated smears.

The normalized distribution of $q$ is proportional to $e^{-V\|q\|^2}d{\rm vol}_{\mathcal M_*}$. If a modulus is kept use $\hat q=\sqrt V q$ on the cone, of law proportional to $e^{-\|\hat q\|^2}d{\rm vol}$. It is independent of (2), since the convergence was uniform in the normal frame. A choice of components in such a frame requires a trivialization or a frame-independent test. This description does not assume a normalizable vacuum measure on unscaled squarks at zero mass.

## 2. Passing the original ghost rows

Use the neutral source table of Principal BV with (1). Write $\Psi_\sigma=P_\sigma\Psi$ and $u_+=u$, $u_-=\bar u$. The limits of the linear and quadratic terms are
$$
 \begin{split}
 s_\infty u_\sigma &=
        b_\sigma\zeta^T C\Psi_\sigma+\theta^\nu\partial_\nu u_\sigma,\\
 s_\infty\Psi_\sigma&=
        b_\sigma P_\sigma\gamma_\nu\zeta\,\partial_\nu u_\sigma
                               +\theta^\nu\partial_\nu\Psi_\sigma,\\
 s_\infty\theta^\nu &=v^\nu(\zeta)=\zeta^TC\gamma_\nu\zeta,\qquad
                   s_\infty\zeta=s_\infty\Xi=0,\\
 M_\infty &=-2(\zeta_+\zeta_-^T+\zeta_-\zeta_+^T)
                         \quad\text{on }\Psi .
 \end{split}                                                       \tag{3}
$$
Here $b_\sigma=-i\sigma\sqrt2$. In particular $d_\sigma/2=b_\sigma$ and the factor in the last line follows by summing two factors $a^{5/2}/\sqrt2$, two factors $1/\sqrt{2a}$ and the coefficient $-8$ against the lattice sum. The source of the translation ghost retains the plus sign in its square compensation. There is no additional quadratic term on $\Xi$.

Here are bounds for the centering in this statement. The scalar variation has the mean of its right hand side removed. For the global translation it is zero by periodicity. For any compact profile it suffices to pair an additional smooth test with coefficient $L^{-4}$. For the global spinor term the test for the mean is the constant $L^{-4}$ on the fundamental box and need not be smooth across a cut. Its squared physical discrete $L^2$ norm is $L^{-4}$. Each physical inverse skew multiplier in (2) of Two spinors is bounded in operator norm by $C(L+a)$ by the AP minimum distance to the corners. Pairing against any one of the bounded $L^2$ tests therefore costs at most $C(L+a)L^{-2}$, tending to zero. Central differences on external test fields can be transferred to their smooth compact test functions first. The average-average pairing obeys the stronger bound $C(L+a)L^{-4}$. Thus the centering is harmless also in products of source insertions. For compact scalar profiles with translation derivatives use summation by parts before taking the scalar mean. These estimates also treat the projected derivatives of ordinary field tests on the centered scalar space.

Let $H_\infty$ denote the linear lift with the signs of [BV (1)–(2)](bv.md) and the corresponding quadratic term from (3). Then the neutral density law of (2), including the limiting evaluation $\Xi=0$, satisfies
$$
                        \Delta_\infty(\rho_\infty e^{H_\infty})=0   \tag{4}
$$
on the global elementary source tests. We state the precise meaning and convergence to avoid using an infinite-dimensional flat Berezin volume.

1. Test the density against a polynomial in the smeared linear fields above, with fixed smooth external antifields and formal rigid ghosts and ghost duals. Extract any fixed coefficient, polarizing the smears independently. For the divergence, move the physical base derivatives in $\Delta$ onto this polynomial by graded integration by parts, leaving the antifield derivatives on the source. Keep the formal ghost terms as written. This defines the weak trace used in (4). On the finite lattice it is exactly the integrated density differential. It does not replace a divergence by the variation of just the action.
2. At each fixed coefficient this weak trace uses finitely many contractions of independently smeared fields, pairings of tests with the right hand sides of (3), and field-independent pairings from the Hessian. The derivative of a test on the centered scalar space includes its constant-mode projection. The estimates just given remove that term in the limit. Exterior derivatives of the test select single smeared spinor rows. The pairing of two smooth test profiles in the Hessian is an ordinary Riemann sum. Differentiation in the formal ghosts only selects coefficients. Thus the original neutral source and its weak differential converge to those of (2)–(3). For the first soft step this uses (3) of Principal BV, with each physical scaling imposed **before** the comparison. The proof uses the original split fields, not an imposed substitution of the summed field into the SUSY table.
3. To prove zero for the limiting global trace, use symmetric finite sets of nonzero periodic Fourier modes on all neutral physical fields, pairing $p$ with $-p$. This auxiliary calculation evaluates the limit on four-space. At a finite set the derivative is exactly $i p_\nu$ and all transformations in (3) preserve the set. The exponent is $-\int\partial u_-\partial u_++\tfrac12\int\Psi^TC\slashed\partial\Psi$. Its first variation vanishes by [Free matter (1)](free_matter.md) and periodicity. The on-shell square cancels against the quadratic term by the free specialization of [Matter (4)](matter_bv.md#3-on-shell-square-and-the-classical-bv-equation) with (1). This square only uses a single momentum, so truncation has introduced no product error. The spinor shifts contracted with $M_\infty$ in the remaining bracket vanish by $\zeta^TC P_\sigma\zeta=0$, and the translation term is a total derivative. The linear divergence is zero by off-diagonal parity, the symmetric momentum trace and the ghost table. Consequently the finite weighted master identity is exact. A trivial external variable evaluated at $\Xi=0$ has no antifield dependence or velocity and contributes zero to the same trace.
4. Remove the mode bound then the period in this auxiliary identity. The $|p|^{-2},|p|^{-1}$ shell bounds and rapid test tails show convergence of every weak coefficient to (2)–(3). This proves (4) with the same weak trace as in step 2. No periodic physical spin structure has replaced the original one in the soft or ultraviolet limits.

Equation (4) is the neutral global statement. A local profile produces the ordinary current variations and derivative-of-profile contacts. A separate proof is needed for prescribed products of singular composites or for norms of microscopic Ward arrays after a derivative. The elementary trace proof has no coincident untested spinor loop.

## 3. A diagonal on the original integration spaces

For the neutral assertion choose any sequence of even boxes with $L\to\infty$, $a\to0$ and any nonzero fixed coupling at each step. Use the desired vertex. At each cutoff the leading empty denominator of Principal BV is strictly positive, with no inverse of a broken kinetic matrix inserted in the full theory. One can impose all required finite orders of source, derivative and placement coefficients at once by finite-dimensional convergence on a compact choice of charts. Exhaust the quotient by such charts with smooth cutoffs in $\hat q$. The normalized mass lost in the limiting physical tests can be made arbitrarily small. For weak source tests use the cutoff **inside** the density differential as in Principal BV. Its derivative in the moduli part pairs with the modulus velocity of order $1/s$ in that theorem. Thus at fixed compact cutoff the extra term tends to zero before removing the cutoff. The original empty mass outside the selected charts is controlled by [Small mass](higgs_limit.md) or [Principal filter](principal_filter.md). This is a diagonal of chart-supported microscopic readings, with no assertion of uniform rates on a singular trivialization.

Choose $s_j$ sufficiently large at step $j$ to make the relative errors in the actual normalized linear combinations and the empty denominator smaller than $2^{-j}$ for the selected finite data. This is possible since the box, renormalizations, test and cutoff norms, and the positive comparison denominator are fixed before the choice. For bounded classes of smooth smears one can divide the error budget by the sum of absolute placement weights over the entire finite grid and exhaust polynomial orders and seminorm bounds. The vertex scale $b_{s_j}$ of Principal filter can tend to infinity, for example as $\sqrt{s_j}$. This gives the stated diagonal with the microscopic vertex unchanged on each fixed ball of the original lattice fields eventually. Its effects on the large light-background configurations are essential.

## 4. Conditional interacting product

For the **projected vertex**, the only extra gauge factor in (1) of Principal BV is a constant. Assume $H$ simply connected simple. Use the simply connected pure hypotheses of [Start](simple_start.md) and [Residual limits section 3](higgs_reduction_limits.md#3-a-conditional-interacting-sector-with-massless-matter) on the actual restricted gauge weight, including the November and repository regularity, scale, vacuum and reconstruction inputs there. Choose the resulting common coupling and box sequence. The same restriction argument applies here because $H$ is the stabilizer of a real principal scalar in $W$. The unbroken $H$ gauge table in (3) of Principal BV is exactly the pure one, with its microscopic defects. Use the renormalized pure word choices and the finite-array tolerances of that construction in the diagonal in section 3.

For a fixed choice of normal and gauge frame, normalized separate-label physical expectations are those of the tensor product
$$
                 \mathcal H_{\rm pure,H}\ \widehat\otimes\
                               \mathcal F_{\rm chiral}^{(m)} .        \tag{5}
$$
This follows from (1) of Principal BV, the $q$-independent limit (2) and the normalized pure results under the stated assumptions. Keeping bounded functions of $\hat q$ adds the direct integral of (5) over its probability law. Intrinsic tests use the corresponding frame transition rules, with the normalizer on the pure data. Without a trivialization the assertion for observables refers to the subspace generated by the chosen invariant readings. The graded sum of the pure charges and those of [Free matter](free_matter.md) acts on the common product core with the translation normalization specified in [Connected groups](connected_groups.md). The common spin and translation ghosts give (4) in the neutral field sector and the [renormalized source identities](simple_bv.md) in the pure sector. Mixed separated products are obtained by the graded product. If using coinciding mixed labels one must also use the prescriptions and hypotheses of [Mixed fields](mixed_fields.md), [Mixed extension](mixed_extension.md) and [Mixed BV](mixed_bv.md) as in Residual limits. Nothing in (4) alone identifies an unrenormalized mixed contact.

For the original vertex (1) of Principal BV retains $\widetilde p_{\mathfrak m}^2$. Its dependence on the links obstructs this use of the pure result in general. There are exceptions, for instance if $H$ acts trivially on $\mathfrak m$, when the factor is a strictly positive free number. No interacting charged SQCD limit, unique vacuum or removal of the fifteen-corner term of the unmodified microscopic density is inferred in general.
