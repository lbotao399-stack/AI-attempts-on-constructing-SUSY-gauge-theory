# Independent review of the six-plane curvature comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2 and E08.2, 28 December 2026 UTC.

**Accept [the pair comparison (1)–(8)](overlap_local_ward_curvature_pairs_dec28.md)**
under the cited hypotheses, working-tree blob
**d822a111342b8fb3abadd5dc4c1e28337bb57624**.
I checked the 26 local inputs, including
[CPaths](overlap_local_ward_curvature_paths_dec28.md)
**151334623f3acf48507d995828297f12dbb144bb** and
[WForce](overlap_local_ward_force_dec28.md)
**5c22572432142aa9d4785edaaae6d5d1390c8807**,
the other 24 against branch head
**8223aaa4dc69939e6f9f101362c306d074da5489**,
including 20 against input main
**3854b445723dc42df7d2602ccdbc5ff6c3feaca7**,
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
trivial imposed center, zero angle, positive exponent,
fixed orientation, all saturations and single denominator.
Use Table's bare $\beta=4/g^2$, its common origin and the
two limit orders of WardLimits.

## Reciprocal pairs and actual connectors

The two cells in a reciprocal pair have intersecting
$10D_*$ neighborhoods. Their widths at most $d/32$
give a common lift for both witnesses. On each axis the
first terminal coordinate is at most the second plus
$10D_*$ and conversely. Both terminal sites furnish the
reverse implication. Two distinct perfect matchings have
at least one alternating cycle of length at least four.
Its weight after counting one free site and polynomially
many offsets is at most $C(1+y)^C a^4$. All other
components have nonnegative powers. This pays even the
absolute linear cost and gives one contribution per
unordered pairing.

Fix all other positions and remove the nonaxial
representatives. The face strips have volume at most
$C a(P+D_*)$. Off them both terminal runs have length
$P>100D_*$. If the spatial coordinates differ, the
final time lines differ, and the earlier time lines
are displaced by $P$ in coordinate 1. If just the
times differ, the penultimate lines have distinct
times, both clear of the two corner times. On the
chosen line a coincidence with any fixed parallel run
fixes a moving coordinate up to the mesh. These
exclusions cost at most $C a(1+y)^C$, including the
allowed offsets. Networks (1) with zero extra slots
or Retained (1) permits this loss at fixed positions.

At a common site one Haar rotation acts on both
terminal colors. The metric contraction has divisor
three by Cells (6). In the orthonormal color frame
the first prefix acts on the left of the metric and
the transpose of the second on the right. Hence the
connector maps the second corner to the first.
Cancel the two terminal segments and all common
segments back to the last unequal corner coordinate
in order $2,3,1,4$. Unless that coordinate is 2,
the remaining segment is at least the smaller side
and has transverse coordinate $v_2$. Off a strip
of the same volume it has a free stretch and zero
single-adjoint mean. The surviving axis-2 segment
is the original grid product. Equal corners give
the identity.

For iteration, keep the stencils and connectors of
the pairs already reduced. Each remaining pair costs
$a^4$ times at most $C_d a^{-4}(1+y)^C$ choices.
Thus the uniform one-pair exceptional bound can be
summed before restoring that pair's full diagonal.
This also justifies restoring nonaxial representatives
with the changed fixed list.

## The actual means on this trajectory

[LocalBasis §2](overlap_spectrum_moments_dec25.md)
**3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**
uses precisely the six columns $F_p/g$. For a plaquette
logarithm in Pauli coordinates their linear scale is
$2/g=\sqrt\beta$. Multiplication of the forward curl by
the average of its four translates gives the factor
$$
       (1+e^{-\mathrm i k_\rho})(1+e^{-\mathrm i k_\sigma})/4.
$$
Its squared modulus gives the cosines in (6).
Disjoint planes have no common bond direction.
With one shared direction each unshared sine is odd
under its own reflection. With equal planes summing
the two squared curl components gives the numerator
in (6). The unfiltered integral is $1/2$ by permutation
of the four axes. Thus $0<\kappa<1/2$. Three color
components give the dot-product entry
$3\delta_{pp'}\kappa$ of LocalBasis. Division by three
in the Haar projection produces (6).

For the change of law in Table §4 I checked
[Antiperiodic transfer §4](overlap_antiperiodic_transfer_dec25.md)
**1a67011c9425be742cd5cff4acbcb73e3a67962d** and
[Passage §1](overlap_joint_schedule_passage_dec26.md)
**38643b7d3b4d7afff33f193983795526fad3569c**.
At $n=d/a$, $\beta/\log n$ lies in a compact positive
interval. For $\ell_\beta=1+\log\beta$ the ratio of
the logarithmic second-moment bound to the scale of
the pure-gauge exceptional exponent is bounded by
$$
  C\frac{n^4(\ell_\beta^2/\beta+\ell_\beta^{17}/\beta^2)}
                {n^4\beta^{-1/15}/\ell_\beta^2}
   =C\left(\ell_\beta^4\beta^{-14/15}
           +\ell_\beta^{19}\beta^{-29/15}\right)
                         \longrightarrow0 .
$$
Cauchy–Schwarz therefore retains exponential suppression
even with the global $C\beta$ envelope. A spin seam
translation acts on twelve slots per site with
determinant one. The unmarked site means inherit the
uniform $C y^{-1/60}$ error. This argument uses only
the mean part of LocalBasis on the new trajectory.

## Measured comparison and limits

Averages §2 admits the new microscopic gauge singlets
with polynomial envelope. Keep their sites fixed until
the scalar comparison of Separated §2 is complete.
The connectors already belong to the enlarged graph.
They stay under the common Haar integral when replacing
the singlet averages by their individual site means.
This yields (4), including the ordinary surface row.
With the empty surface estimate and the signed
combination of CPaths §4 it gives (5), since
$S_N^{2-\epsilon}/y^{1/40}\to0$.

Without a microscopic insertion Local (3) gives
$a^{5/4}$ in the weighted square norm for one
difference. Retained (1) bounds the mass. Every
other factor at this step costs at most a polynomial
in $1+y$. For an ancillary raw output two-form one
can expand the contracted microscopic site in
$B_t C^{-1}B_t^T$. The two columns give local
first-step windows in the passage errors. Their
color contraction leaves no extra root. In the
main bounds Retained (7) gives, at fixed $t,d$,
$$
               C_{\epsilon,t,d}a^{-4}
                        (a^{5/2-\epsilon})^2
                   =C_{\epsilon,t,d}a^{1-2\epsilon}.
$$
This permits the pointwise treatment in Contacts (3).
After reduction only bounded connector tests multiply
the old contact errors. Sewing (2) applies on the
physical marginal.

On a diagonal the diameter $2a$ of one fine cube
gives the stated Lipschitz error. At $2n$ labels
the number of unordered matchings is $(2n)!/(2^n n!)$.
Cell intersections partition each paired integration
region. The operator norm of a connector is at most
one, proving (8). For joint tests use the smooth
position orders of WardLimits §3. The variation
estimates are on the graph. The spatial quadrature
uses the indicated regularity.

Use precisely (1) on both sides of WForce (5) at
each cutoff. The current cancellation and the active
sets of Near are unchanged since the added positions
are even and independent of the distinguished root.
The ordered variation differentiates both original
factors of each transported clover. Only after the
bounded comparisons can one use (6)–(7) and the
fixed graph and local volume limits.

I checked 810000 nested-cell placements, 5568 pairs
of distinct matchings through eight labels, 46656
adjoint entries on the proper signed permutations
of three coordinates and 13824 plane matrix entries
at 384 signed and permuted rational half-angle data.
All checks used exact arithmetic. This review concerns
the completed coefficient. Separate inverse terms and
a spectral gap are outside the claim.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
