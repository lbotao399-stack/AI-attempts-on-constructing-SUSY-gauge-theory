# The complete source does not inherit the vacuum's two-traversal factor

Human operator: Guo Shaoyang. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root`. Wilson–Majorana B08 supplier work, 1 December 2026.

## 1. Domain and the original quantity

Keep the original periodic compact SU(2) links, one adjoint Majorana field,
the original Pfaffian orientation, and temporally antiperiodic fermions.
The endpoint under investigation is

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
\beta_N=4\log N,\quad m_+=1/2592.
\tag{1}
\]

The estimates in this note hold on every compact gauge history for every
positive real mass. Their application here is restricted to
\(0<m\le1/2592\). No extension to a negative-mass probability is made.

Write \(R_m=D_W(m)^{-1}\), leaving the symbol \(C\) for the original charge
matrix. The charge matrix is unitary in the pinned project basis, so it can
be absorbed into a source row without changing the operator norm below.
All four spinor and all three color components remain in every operator.

The original numerator is still

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1.
\tag{2}
\]

Every product in (2) has two independent physical histories. Using (2)
imports the complete Ward identity from #247's `original_condition.md`;
it does not omit the cubic defect or its contacts. This note estimates
the complete two-gluino contractions defining these readouts, not an
arbitrary higher-source hierarchy.

## 2. The all-field inverse bound

With \(P_\mu^\pm=(1\pm\gamma_\mu)/2\), the original operator is

\[
D_W(m)=(4+m)I-H,\quad
H=\sum_{\mu=0}^3H_\mu,\quad
H_\mu=P_\mu^-T_\mu+P_\mu^+T_\mu^\dagger.
\tag{3}
\]

Each \(H_\mu\) is unitary: spin projectors commute with the adjoint shifts,
the projectors are orthogonal, and the temporal seam sign is unitary.
Thus \(\|H\|\le4\). For fixed site sets \(A,B\), let \(P_A,P_B\) be the full
site-spin-color projections and let \(d(A,B)\) be their periodic nearest
neighbor graph distance. The Neumann series has no contribution with
fewer than \(d(A,B)\) hops. Therefore, setting \(r=4/(4+m)<1\),

\[
\boxed{\|P_A R_m P_B\|\le m^{-1}r^{d(A,B)}}.
\tag{4}
\]

This proof uses every Wilson hopping orientation; it is not a projection
onto a free momentum block. It is uniform in the gauge configuration and
volume at each fixed positive mass. The constants deteriorate at zero
mass, as explicitly displayed.

For time-separated supports there is a stronger version. Integrate all
spatial hopping exactly in
\(A_m=(4+m)I-\sum_{j=1}^3H_j\). This is block diagonal in time and has
\(\|A_m^{-1}\|\le(1+m)^{-1}\). The series
\(R_m=\sum_{n\ge0}(A_m^{-1}H_0)^nA_m^{-1}\) therefore proves

\[
\|P_A R_mP_B\|\le m^{-1}q^{d_0(A,B)},\qquad q=(1+m)^{-1},
\tag{4a}
\]

where \(d_0\) is the periodic distance between the time supports. No
spatial gauge link is frozen or replaced by a free field. In the formulas
below, \(r^d\) can accordingly be replaced by \(q^{d_0(E,F)}\), including
each of its displayed powers. The conditional supplier and the distinct
reviewer checked this improvement separately.

## 3. A marked open line crosses the separation only once

Let \(e\ne f\) be links, \(E\) and \(F\) their two endpoint sets, and
\(d=d(E,F)\). Differentiate along unit color generators in the source
normalization \(T_a=-i\sigma_a/2\). Let \(D_e=X_eD_W\) and \(D_f=X_fD_W\).
They are supported on \(E\) and \(F\), respectively. The complete edge
matrix has rank eight and norm one; in particular neither the backward
hopping block nor a spinor eigenspace is dropped. Distinct links obey
\(X_eX_fD_W=0\), and their derivative operators commute.

Use subscripts for full blocks, e.g. \(R_{EF}=P_E R_mP_F\). Differentiating
the inverse twice gives the exact identity

\[
X_eX_fR_{EF}
=R_{EE}D_eR_{EF}D_fR_{FF}
+R_{EF}D_fR_{FE}D_eR_{EF}.
\tag{5}
\]

Combining (4) and (5) gives

\[
\boxed{\|X_eX_fR_{EF}\|
\le m^{-3}\bigl(r^d+r^{3d}\bigr)}.
\tag{6}
\]

The two summands have different geometries. The first goes from the
source side to the other side once; the second goes across three times.
In contrast, the logarithmic vacuum Pfaffian derivative closes the line,

\[
X_eX_f\log\operatorname{Pf}_C D_W
=-\tfrac12\operatorname{Tr}(R_mD_eR_mD_f),
\qquad
|X_eX_f\log\operatorname{Pf}_C D_W|
\le4m^{-2}r^{2d},
\tag{7}
\]

where \(\operatorname{Pf}_C D_W=\operatorname{Pf}(CD_W)/\operatorname{Pf}(C)\).
The factor in (7) belongs to the vacuum density, not automatically to an
inserted open line.

For completeness, take full matrix-valued endpoint rows \(h,k\), with
\(h\) depending on \(U_e\) and the fixed exterior but not on \(U_f\), and
\(k\) depending on \(U_f\) and the fixed exterior but not on \(U_e\).
Set \(h_0=\|h\|\), \(h_1=\|X_eh\|\), \(k_0=\|k\|\), \(k_1=\|X_fk\|\),
using supremums along any path on which an integrated bound is desired.
The complete Leibniz rule, including both row derivatives, gives

\[
\boxed{\begin{aligned}
\|X_eX_f(hR_{EF}k)\|\le r^d\left[
\frac{h_1k_1}{m}
+\frac{h_1k_0+h_0k_1}{m^2}
+\frac{h_0k_0}{m^3}(1+r^{2d})\right].
\end{aligned}}
\tag{8}
\]

For a source row supported on a single endpoint, use its zero extension
to the full set \(E\) or \(F\). The original timeslice sums and both centered
time-difference terms are summed with their actual coefficients after
(8); none is replaced by one representative site or spinor. If a proposed
row depends on both variable links, its additional row derivatives must
also be retained. Equation (8) explicitly does not cover such a row by
pretending it is exclusive to one link.

## 4. Exact coefficient diagnostic in the original Wilson stencil

This is a coefficient identity, not an interacting endpoint evaluation.
On the actual \(N^4\) periodic lattice take \(N\ge36\), \(t=N/3\), endpoints
\(x=0\), \(y=t\widehat0\), and two distinct temporal links along the unique
shortest path between them. There is exactly one length-\(t\) path: every
step is in the positive temporal direction. Thus, in the original
Neumann expansion,

\[
(H^t)_{0,t\widehat0}=P_0^-\otimes R_0R_1\cdots R_{t-1}.
\tag{9}
\]

At identity adjoint links, marking two different path links by the same
unit generator \(J_a=\operatorname{ad}(T_a)\) gives

\[
X_eX_f(H^t)_{0,t\widehat0}=P_0^-\otimes J_a^2\ne0.
\tag{10}
\]

The reversed endpoints \(t\widehat0\to0\), without crossing the seam,
retain \(P_0^+\otimes J_a^2\ne0\). A shortest backward path instead
starting at zero and ending at \((N-t)\widehat0\) crosses the antiperiodic
seam once and has the additional minus sign. Both signs are checked in
the replay. The two orientation blocks each have rank four. For the first and last links,
the distance between their endpoint sets is \(t-2\), not \(t\).
With \(z=(4+m)^{-1}\), (10) occurs at order \(z^{t+1}\) in \(R_m\).

Consequently a coefficientwise argument claiming that every doubly
marked open line needs two traversals is false in the original stencil.
This does **not** exclude a different resummed or gauge-integrated
cancellation. It does not prove a lower bound at the admissible small
mass, and the identity-link background is not used as a substitute for
the interacting gauge law. The clover source vanishes at identity links;
(10) is a test of the inverse factor only, not a nonzero physical current
there.

## 5. Consequence for conditional endpoint work

The actual-law conditional correlation theorem in
`conditional_dependence.md` controls functions exclusive to the
two selected links. Equations (5)–(10) show why the complete cofactor
payload must be kept when applying it to B08. The payload already depends
on both links through the open propagator. Its controlled derivative
remainder has a one-traversal bound. In addition, averaging over the
exterior leaves its covariance, and (2) still uses independent histories.

No signed enclosure of \(P(m_+)\) is produced by (4), (6), or (8).
They supply explicit quantities for testing a proposed conditional
approximation before it is allowed into an endpoint certificate. The
exact source-preserving repair is the two-potential decomposition in
`source_sewing.md`; it retains a signed leading open line and explicitly
bounds a three-traversal remainder. The remaining signed input is
recorded in `endpoint_handoff.md`.

## 6. Replay and its boundary

`verify_open_source.py` uses exact rational arithmetic. It checks both
noncommuting inverse-derivative orderings, their omitted-order negative
controls, the original four-spinor projectors and all three adjoint
generators, and the full four-dimensional shortest-path count at
\(N=36,t=12\). It performs no original gauge integration and does not
numerically certify (4) for arbitrary fields: the proof of that uniform
claim is (3)–(4).

Pinned sources and exact content hashes are in `sources.json`. Original
normalization: `current_and_ward.md` (1)–(3), (9), (13), (19)–(21), and
`positive_mass_contact.md` (3)–(7). The project gamma basis is taken from
`team_20261124/b08/verify_b08.py`, function `clifford`.
