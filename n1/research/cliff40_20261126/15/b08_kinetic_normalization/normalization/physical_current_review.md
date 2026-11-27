# Independent internal AI review of the full clover-current kernel obstruction

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/normalization_research`.
Input: `2ff35ee69e7c133c65a9efdfd465145e667ff2aa`, PR166, Issue149.

**Decision: accept the stated complete pointwise obstruction, the exact
four-current residue, and the zero-mass kernel classification. No
integrated normalization theorem or new milestone completion follows.**

The reviewer did not author the physical-current proof or verifier.
The reviewer authored the companion kinetic coefficient note. The
physical-current author is `/root/physical_ward_research`; the coordinator
`/root` proposed its kernel classification and is credited in that note.
This is separately attributed internal AI review, not external human
refereeing, formal verification, or a review of any future publication.

## Original conventions and whole-field construction

I read the full original current/clover source and complete source-probe
conventions. Fresh GitHub content reads at the exact input commit returned
the same Git blob hashes as the complete source bytes used in this review:
`05529a8a27a14f7d99d927dc5f1daac5a51e85f5` for the current and
`ff60d94a8f9a5c9ef51224e83d31c4b307867a80` for the source probe.
The exact paths and file hashes are retained in the review snapshot.

The specified links fill all `4N^4` positions. The only nonidentity
links are the direction-2 powers of `(3I+4i sigma_3)/5` and the complete
temporal seam `i sigma_1`; these are genuine compact SU(2) links.
No smoothness restriction or altered physical action is used.

The identity `Re D_W(0)=sum_mu (T_mu-I)^dagger(T_mu-I)/2` forces every
kernel field to satisfy all original parallel-transport equations.
The identity directions and the `x_1=0` direction-2 row make such a
field constant on the whole fundamental cell. The direction-2 rotation
at `x_1=1` leaves exactly the third color. The original antiperiodic
seam multiplies `Ad(i sigma_1)` by minus one and fixes that third color.
Exactly four spinor positions remain unrestricted, giving the complete
kernel dimension four for every `N>=3`.

All four leaves of the 12-clover at `(1,1,0,0)` have the displayed
fundamental product. Their sum is precisely `4i sigma_3/5`.
Every leaf in each of the other five planes is the identity, including
the temporal leaves when `N=3`: they traverse the intervals `0 to 1`
or `1 to 2`, never the thermal seam. Thus the original ordered-curvature
factor one half gives `gamma(F^3)=-(8/5)gamma^{12}` exactly.
All four spinor outputs of each current are retained; its restriction
to the complete kernel is invertible and has the declared determinant.

## Full source coefficient, sign, and exact mass residue

The complete augmented skew matrix has all `12N^4` original physical
rows and four additional source-tag rows. Its off-diagonal signs agree
with the source exponent `eta F lambda`: minus one half of its full
quadratic form gives the original action plus that source term.
The half-dimension is `6N^4+2`, an even number, so replacing the full
skew matrix by its negative changes neither its Pfaffian nor the
four-tag coefficient. The scalar normalization remains the original
`Pf(C)`.

The invertibility argument uses the transpose bilinear pairing of a
complex skew matrix, as it should. Its right kernel is also its
transpose left kernel. The current maps that entire kernel onto all
four source outputs, forcing first the source coordinates, then the
physical kernel coordinates, to vanish. This proves the augmented
matrix is invertible; no physical coordinate is removed from the
Pfaffian calculation.

The kernel is also the adjoint kernel. Consequently a nonzero vector
in it cannot be the image of a generalized zero vector, proving that
zero is semisimple. The determinant has zero order four and the
oriented Pfaffian zero order two. Constant third-color spinors have
squared lattice norm `N^4` times their spinor norm. The current's
entire covariance residue is therefore the full spinor congruence
with coefficient `64/(25N^4)`. Its four-source Pfaffian has absolute
residue

\[
\left(\frac{64}{25N^4}\right)^2
=\frac{4096}{625N^8}.
\]

This proves the stated `m^2 |P_{m,I}/w_m|` limit. The physical
four-current rescaling multiplies it by exactly `a^{-14}g^{-4}`.
The two-source vanishing at corank four is fully compatible with
the nonzero four-source saturation; the argument does not conflate
these degrees.

The separate scope reviewer supplied two independent auxiliary
Grassmann sign controls, with complete coefficients 399 and 48 and
the required sign reversal after one tag transposition. I inspected
that calculation. Those two auxiliary controls are separately
attributed and are not included in this proof's 33 primary checks.

## Classification and proof boundary

The whole kernel is the real parallel-color solution space, complexified
and tensored with all four spinors. Evaluation at any vertex is injective.
The thermal holonomy must act as minus one on its evaluated color
values. A proper orthogonal three-dimensional matrix has at most two
independent minus-one eigenvectors. Hence the complete kernel dimensions
are exactly among zero, four and eight.

At dimension eight every original plaquette adjoint holonomy fixes two
independent parallel colors and their cross product, and is the identity.
Every fundamental plaquette is therefore central, equal to `I` or `-I`.
All original clover leaves have zero antisymmetric difference. All
current rows then vanish everywhere, while mixed raw-source saturation
remains part of the unchanged source algebra. This validates the exact
scope of the strengthening proposed by `/root`.

The constructed dimension-four field has zero kinetic quadratic form
on a kernel vector but a nonzero current row there. It disproves the
proposed full-domain quadratic domination by `Re D_W(0)`, and any
finite pointwise vacuum-Pfaffian majorant for the complete current norm
through bare zero mass. It does not establish a divergence after
gauge integration, a nonzero integrated theta coefficient, failure
of an actual negative critical trajectory, or an obstruction to an
integrable treatment of near-kernel neighborhoods. The full original
signed partition and actual tuned-domain requirements remain open.

## Actual replay and exact arithmetic

I copied the frozen proof and verifier bytes into a temporary directory
and independently ran `python3 -I -B verify_clover_current_kernel_obstruction.py`
there, so the replay did not modify the author's certificate. The
resulting certificate is saved as `physical_current_review_replay.json`
and is byte-identical to the author's certificate. All **33 declared
grouped checks passed**. The complete `972`-row Wilson matrix has
rank `968`; the full `976`-row augmented matrix has rank `976`; the
four-current residue is exactly `4096/4100625` at `N=3`.

The modular calculation reduces the actual Gaussian-rational entries
whose denominators are invertible modulo `65537`, with `i` sent to
`256`. The prime and square-root identity are checked exactly. It
does not assert a map on all Gaussian rationals. A surviving minor
gives a valid rank lower bound in the original coefficient field;
the four displayed exact kernel vectors provide the matching upper
bound for the Wilson matrix. The integer matrix products and
elimination products remain within their stated signed-64-bit range.
No floating-point tolerance is used.

The arbitrary-period proof, semisimplicity, exact mass limit and
classification are analytic arguments reviewed above; they are not
inferred from the finite fixture or its modular rank. Actual file
hashes and the replay hash are recorded in the companion snapshot.
