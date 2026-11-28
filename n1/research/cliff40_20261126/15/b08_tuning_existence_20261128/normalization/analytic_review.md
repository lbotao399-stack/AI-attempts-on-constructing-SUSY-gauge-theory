# Distinct analytic review of the explicit signed-partition floor

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/tuning_sign`. Reviewed on 28 November 2026 UTC.
Input commit: `47c86c54fef029f2fd68d024d02c39a605bd7459`.

**Result: PASS within the stated scope; no blocking issue found.**
This is an internal AI mathematical review, not a human review or a
formal proof-assistant certificate. I did not author the reviewed proof
or its checker. The proof identifies `/root` as its author,
`/root/tuning_rg` as the contributor who identified the stronger existing
mass comparison, and `/root/tuning_scope` as the contributor of the
coarser rational floor. I checked both contributed consequences distinctly.
My authorship of the separate auxiliary thermal sign-obstruction packet
does not contribute evidence for the partition theorem reviewed here.

## 1. Exact objects and imported normalization

I read the complete new proof and checker and the relevant parts of the
two imported original-model notes. The local source copies have Git blob
digests `4ee9b8002ebc3b729d54cf3f2a25879079a0f901` and
`14dc55340136eef63fb2fbaab020697ac6f6c223`, respectively, matching the
repository blob map. Their complete SHA-256 digests and paths are in the
review snapshot.

Equation (7) of the imported Wilson mass-normalization proof is exactly

\[
Z_m\ge(1+m)^{6V}Z_{\rm gauge}>0,\qquad m>-1.
\]

Here the existing \(V\) is the full four-dimensional site count. The
source keeps the original normalized Berezin orientation, all \(12V\)
Majorana variables, and the original antiperiodic thermal trace. Its
large-positive-mass limit retains the leading integrated coefficient
\(Z_{\rm gauge}\); it never sets that coefficient to one. The transfer
comparison uses the ordering of positive-transfer eigenvalues and their
trace sums, rather than an invalid ordering of noncommuting operator
powers. The new theorem explicitly fixes theta zero and the original
unfluxed center background, inheriting the same finite-lattice and
thermal assumptions. It does not infer pointwise positivity of a
many-time Pfaffian from positivity of the integrated partition.

The original gauge plaquette weight is
\(\exp[-\beta(1-\operatorname{tr}_{\mathbf2}U_p/2)]\), as stated in
equation (1) of the thermal endpoint source. This is the normalization
used in the new plaquette estimate. The new proof first invokes the
complete signed comparison and only then estimates the positive
\(Z_{\rm gauge}\). A restriction of the signed physical Pfaffian
integral would not establish the claimed lower bound; that invalid step
is explicitly excluded and has an exact negative-control check.

## 2. Normalized Haar volume and all-link action estimate

The exact normalized Haar volume for an \(SU(2)\) angle ball of radius
\(r\), with \(0<r\le1\), is

\[
\frac2\pi\int_0^r\sin^2s\,\mathrm ds
\ge\frac{25}{54\pi}r^3
>\frac{25}{216}r^3
>\frac{r^3}{9}.
\]

The lower Taylor estimate \(\sin s\ge s-s^3/6\ge5s/6\), together
with \(\pi<4\), proves every step. In particular,
\(25/216-1/9=1/216>0\); no normalization constant from a Euclidean
coordinate chart has replaced Haar measure.

For \(r=1/(4\sqrt\beta)\), \(\beta\ge1\), the bi-invariant group
distance satisfies the triangle inequality for every ordered product of
four link factors, including the prescribed inverse factors. Thus

\[
\beta(1-\operatorname{tr}_{\mathbf2}U_p/2)
\le \frac{\beta}{2}(4r)^2=\frac12.
\]

This argument does not assume commuting plaquettes. There are exactly
\(4V\) independently integrated original links and \(6V\) original
plaquettes, so

\[
Z_{\rm gauge}\ge
e^{-3V}(576\beta^{3/2})^{-4V}
=(576^4e^3\beta^6)^{-V}.
\]

The powers \(3V\) and \(6V\) and the coefficient \(576=9\cdot4^3\)
are correct. Restriction here is an estimate of a positive integral;
all remaining regions are retained in the original integral. There is
no gauge fixing, deletion of link variables, alteration of the thermal
law, or restriction of physical fermion states. Combining this estimate
with the imported signed mass comparison proves the stated theorem for
every \(m>-1\) and \(\beta\ge1\) in its inherited finite-lattice scope.

## 3. Whole rectangle and prescribed coupling

For \(|m|\le1/2592\) and \(4\le\beta\le4N\), the substitutions
\(1+m\ge2591/2592\) and \(e^3<27\) prove the strict rational floor
in equation (3). The coarser estimate has the exact power count

\[
6+4\cdot10+5+6\cdot2=63,
\qquad
Z_N>(2^{-63}N^{-6})^{N^4}.
\]

At \(N=36\),

\[
36^4=1679616,\qquad 36^6=2^{12}3^{12},
\]

\[
(63+12)1679616=125971200,\qquad
12\cdot1679616=20155392.
\]

Consequently the denominator in equation (3b) is precisely
\(2^{125971200}3^{20155392}\). The strict inequalities follow from
the strict elementary bounds already used; they do not depend on any
numerically rounded transcendental evaluation.

The prescribed fixed-coupling substitution
\(\beta_N=4\log N/K_0\) gives equations (12) and (13) with the exact
sixth powers of \(K_0\), \(4\), and \(\log N\). Its condition
\(\beta_N\ge1\) is stated. It does not permit choosing a new coupling
for each cutoff. Admission of that prescribed sequence to the narrower
conditioning rectangle remains the separately cited strategy result.

## 4. Exact comparison with the older floor

Equation (8) of the imported thermal endpoint source does give
\(e^{-12\beta V}(1+m)^{6V}\) on its original mass interval.
Therefore the ratio of the two explicit floors is exactly

\[
\left[\frac{e^{12\beta-3}}{576^4\beta^6}\right]^V.
\]

The rational inequalities
\((8/3)^7>576\) and \((8/3)^3>16\), with \(e>8/3\), imply
\(\log576<7\) and \(\log4<3/2\). The logarithm per site is
strictly greater than \(8\) at \(\beta=4\), and its derivative on
\(\beta\ge4\) is at least \(21/2\). This proves the stated strict
improvement throughout the conditioning rectangle. The comparison with
the older theorem is understood on their common original mass domain;
the new theorem itself has the broader \(m>-1\) domain inherited from
the stronger mass supplier.

## 5. Independent replay and limits

I ran the default exact checker under `python3 -I -B`. It exited with
status zero and matched the frozen certificate. The saved
`reviewer_replay.json` is byte-for-byte identical to that certificate.
All **eight declared grouped checks** pass. The 3,888 exact ordered
\(SU(2)\) products, including 2,592 cases with noncommuting first two
factors, belong to one of those groups; they are not counted as 3,888
separate theorem checks. The finite examples check full ordered
products using rational arithmetic. The analytic Haar and triangle
inequalities establish the continuum statement, rather than any finite
sample of gauge fields. No floating-point integration is used.

The new result supplies an explicit lower bound for the actual signed
partition. It does not evaluate the complete \(N=36\) physical integral
and does not establish a Wronskian margin, a Ward-numerator sign, an
actual tuned mass, its scaled-mass limit, a compatible interacting
trajectory, or critical source locality. The existing normalized-source
bounds already cancel the same pure-gauge integral; the new absolute
partition floor is not credited with improving those bounds. It does
not turn the signed gauge functional into a positive classical measure.

**Acceptance: the stated auxiliary actual-model quantitative improvement
is supported. Additional milestone credit remains zero; the accepted
score remains \(202/5=40.40\).**
