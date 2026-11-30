# Spatial parity preserves the original mixed electric–magnetic readouts

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/oriented_center_35`. 29 November 2026 UTC. Independent mass-tuning
lane, Issue 149, `cliff40-15`. Exact input: PR 218,
`c8b274878f901690f7f3a9e6861bcdaba3c1fdf3`.

This is an exact symmetry calculation in the original compact
Wilson–Majorana law. It rules out elimination of the remaining mixed
center by spatial parity. It does **not** prove that the actual center
is zero, nonzero, positive or negative. It supplies no tuned mass,
determinant exclusion or completion credit. The reviewed score remains
`1011/25=40.44`.

## 1. The original action and oriented measure

At each original site apply spatial inversion to all fields and links:

\[
\begin{aligned}
\lambda(x_0,\mathbf x)&\longmapsto
i\gamma_0\lambda(x_0,-\mathbf x),\\
U_0(x_0,\mathbf x)&\longmapsto U_0(x_0,-\mathbf x),\\
U_i(x_0,\mathbf x)&\longmapsto
U_i(x_0,-\mathbf x-\hat i)^{-1}.
\end{aligned}
\tag{1}
\]

All coordinates are the original periodic lattice coordinates. Time is
unchanged, so the original antiperiodic fermion boundary and the
separation `t=N/3` are unchanged. Haar measure is invariant under the
link permutations and inversions in (1). Every plaquette is mapped to
a reflected plaquette or its inverse, preserving the complete Wilson
gauge action.

The [original Clifford and charge-conjugation convention][clifford]
gives

\[
\begin{gathered}
\gamma_0^T C\gamma_0=-C,\qquad
(i\gamma_0)^T C(i\gamma_0)=C,\qquad
\det(i\gamma_0)=1,\\
(i\gamma_0)^{-1}\gamma_0(i\gamma_0)=\gamma_0,\qquad
(i\gamma_0)^{-1}\gamma_i(i\gamma_0)=-\gamma_i.
\end{gathered}
\tag{2}
\]

For the Wilson hopping term, the two temporal spin factors
`1-gamma_0` and `1+gamma_0` are preserved. Spatial inversion exchanges
the forward and backward parallel transports, while (2) exchanges
`1-gamma_i` and `1+gamma_i`. The original Wilson Laplacian, mass term
and entire fermion action are therefore invariant at the same bare
mass. The phase `i` in (1) is necessary: using `gamma_0` alone changes
the sign of the mass bilinear.

There are four spinor coordinates for each of the three adjoint colors
at a site. The spin transformation has determinant
`det(i gamma_0)^3=1`. A transposition of two site blocks permutes twelve
Grassmann coordinates past twelve others and has sign
`(-1)^(12*12)=1`. Every site permutation is a product of such
transpositions. Thus the complete transformation of the fixed ordered
Berezin measure has determinant one. The original oriented Pfaffian,
including its sign, is preserved by the resulting congruence of the
full antisymmetric fermion matrix. No absolute Pfaffian or conditional
fermion normalization has been substituted.

## 2. Complete clovers and source response

Reflection permutes all four based leaves of each original clover.
For one temporal and one spatial direction it exchanges these leaves
with the inverses of the leaves; for two spatial directions it
permutes them with the orientation preserved. The exact clovers obey

\[
F_{0i}(x_0,\mathbf x)\longmapsto-F_{0i}(x_0,-\mathbf x),
\qquad
F_{ij}(x_0,\mathbf x)\longmapsto F_{ij}(x_0,-\mathbf x).
\tag{3}
\]

No curvature expansion enters (3). At the reflected argument,

\[
\begin{aligned}
\chi^E&\longmapsto
\sum_{i,j}\gamma_0\gamma_i(-F_{0i}^{j})
i\gamma_0\lambda^j=i\gamma_0\chi^E,\\
\chi^B&\longmapsto
\sum_{i<k,j}\gamma_i\gamma_k F_{ik}^{j}
i\gamma_0\lambda^j=i\gamma_0\chi^B.
\end{aligned}
\tag{4}
\]

These are identities of full spinors, with the original free output
index `a` retained. Consequently `chi`, `T_0=gamma_0 chi^E` and
`S_0=gamma_0(chi^B-chi^E)` all transform by `i gamma_0`. The unchanged
time derivative gives the same transformation for their centered
time derivatives.

For the complete spatial supercurrent the corresponding vector sign
is `S_i -> -i gamma_0 S_i`, while `partial_i^c -> -partial_i^c`.
Therefore the full original divergence
`sum_mu partial_mu^c S_mu` transforms by `i gamma_0`, with every
spatial term retained.

The complete original defect `B_0` has this transformation as well.
Indeed, spatial inversion exchanges the outgoing and incoming link
derivatives and inverts the spatial link. Their endpoint-averaged sum
is preserved for a temporal link and changes sign for a spatial link.
The gauge force and the gauge derivative of the **complete fermion
action** have these same signs. In each term their signs cancel the
sign from commuting `i gamma_0` through `gamma_mu`. This proves the
transformation of the original point-split cubic term, with both
endpoint derivatives retained. The Wilson Laplacian and
`gamma(F) D_W lambda` have the transformation in (4). The original
polynomial identity defining the full `R` then gives that same
transformation for `R`, hence for every term of `B_0`. This uses the
complete defect formula and polynomial identity in the inherited
`full_ward_defect_adjoint.md`, equations (1), (7) and (8); no equation
of motion or separated contact deletion is used. The exact full source
is pinned [here][ward].

The mass insertion `Sigma=(1/2) sum_x lambda_x^T C lambda_x` is
invariant by (2). Therefore mass derivatives and their full connected
normalization contacts commute with this change of variables. The
same action identity applies before source differentiation, so every
source insertion and all its normalization contacts are transported
together. It applies separately to each of the two independent
histories in the original Ward numerator.

The coherent adjoint is consistent with the phase in (1):

\[
(i\gamma_0)^*(-C\gamma_0)=(-C\gamma_0)(i\gamma_0).
\tag{5}
\]

Thus the parity change does not alter either thermal orientation of
the original complete marked kernel.

## 3. Both original mixed readouts are parity even

For either complete mixed two-source covariance, use the [original
matrix notation and contractions][readouts] `mathcal G` with its two
uncontracted spinor outputs.
The timeslice sum is preserved, and the second source is at the
original spatial origin. Equations (1) and (4) give

\[
\mathcal G\longmapsto
(i\gamma_0)\mathcal G(i\gamma_0)^T
=-\gamma_0\mathcal G\gamma_0^T.
\tag{6}
\]

Both of the unchanged original scalar readouts are invariant:

\[
\begin{aligned}
\operatorname{tr}\!\left(C[-\gamma_0\mathcal G\gamma_0^T]\right)
&=-\operatorname{tr}(\gamma_0^T C\gamma_0\mathcal G)
=\operatorname{tr}(C\mathcal G),\\
\operatorname{tr}\!\left(C\gamma_0[-\gamma_0\mathcal G\gamma_0^T]\right)
&=-\operatorname{tr}(\gamma_0^T C\mathcal G)
=\operatorname{tr}(C\gamma_0\mathcal G).
\end{aligned}
\tag{7}
\]

The same statement holds after the original centered time difference.
In particular, spatial parity does not force either surviving
electric–magnetic contribution to the signed Ward numerator to
vanish. It transports the complete original unfiltered determinant
probe by the same `i gamma_0`, leaving its physical pairings invariant.
The uncomputed mixed center and its error enclosure must
still be compared in the original physical integral at the same mass
and `beta_N=4 log N`.

## Verification and scope

`verify_spatial_parity_nonelimination.py` independently evaluates the
original four-spinor Clifford matrices with exact arithmetic, every
temporal and spatial hopping spin factor, all four clover leaves in
all six planes, the twelve-coordinate site-block Berezin determinant,
and both original trace functionals on a general covariance matrix.
Those are its six executed groups. The transport of the full cubic
defect and connected normalization contacts is the analytic argument
in Section 2, not an executed verification of those source integrals.
The verifier does not evaluate a gauge integral or introduce a
physical projection. The independent acceptance reviewer separately
checked (2) and (7). These are internal AI checks, not external human
review or a formal proof-system certificate. The original three source
files are copied byte for byte under `inputs/`, with their pinned Git
blobs and SHA256 values in `source_registry.json`.

This note is a failed-shortcut record. It is not a fixed-trajectory
Ward bracket, a nonzero physical determinant at a tuned mass, or a
uniform small-residual estimate. B08.3 remains open.

[clifford]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8b274878f901690f7f3a9e6861bcdaba3c1fdf3/n1/research/cliff40_20261126/15/b08_signal/determinant/verify_physical_current_discrete_wronskian.py
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8b274878f901690f7f3a9e6861bcdaba3c1fdf3/n1/research/cliff40_20261126/15/b08_defect/strictness/full_ward_defect_adjoint.md
[readouts]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8b274878f901690f7f3a9e6861bcdaba3c1fdf3/n1/research/cliff40_20261126/15/b08_blocked_mass_20261129/transfer/inputs/physical_current_discrete_wronskian.md
