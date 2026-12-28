# Scope review of Ward counterterms from separate vacuum gaps

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E15.2 and E16.2.
Li Botao, operator. Author OpenAI Codex GPT-6 /root.
Distinct same-family internal AI reviewer OpenAI Codex GPT-6 /root/heat_audit.

**Accept the amended [sector argument](overlap_gap_ward_sector_jets_dec28.md)
and its [Lean component](WardSectorJets.lean) within the stated conditional scope.**
The input main is **f9433a47e12cd92df7b35e210f1693d0f94c918f**.
I reviewed **4dba07e531856e3dc9af955b52cb7f279fb82a86**, prose blob
**4a86be0c2de8a6ff32c85977c0642b205ea2b8e7**, and its amendment
**9699df226525bda0776d7325281ea70a45c63e78**, prose blob
**259399b8f7d6f4377470291f4e748f75e66ca870**.
The Lean blob **2c4250cef2344b9a799eb291de0cc9634000a404** is unchanged.
The amendment corrects the description of the hypotheses of the Lean
theorems. The proof already supplied bounded measurable singletons
of global mean zero on a probability space.

I checked the eleven cited local blob identities and their uses here.
I take the November estimates and their adjoint extensions as inputs.
Keep the fitted massless SU(2) adjoint Majorana half-overlap, positive
exponent, fixed orientation, smooth collar, periodic links, four
antiperiodic spin directions, trivial imposed center, zero angle,
all saturated terms and one original signed vacuum division. Remove
the cutoff at fixed selected period before the local period limit,
with the same coupling and zero-energy qualifications.

## Dependence on the gap

Take the sector thresholds directly or use [Sector (2)](../mass_gap_20261227/gap_sector_dec27.md)
with the separated coefficient from [Nonvanishing (1), (11)](../mass_gap_20261227/gap_nonvanishing_dec27.md)
under its comparison hypotheses. In a good sector $\lambda$,
[Fibers (3)–(6)](overlap_diagonal_density_fibers_dec26.md)
provides a rank-one vacuum projection. In [Connected §1](overlap_gap_ward_connected_dec27.md),
the split for $n\ge2$ slots of diameter $R$ has axial gap at least
$R/(2(n-1))$. Rotation and the local changes factor across the
split once the fixed margins fit. Projecting there factors the
moment functional, killing the mixed logarithmic coefficient.
[Tempered (1)–(2)](overlap_diagonal_density_tempered_dec26.md)
controls the telescoping differences and the bounded-diameter case.

For the chosen $0<d_\lambda\le1$, the loss of a fixed time length
costs a bounded factor. The joint test estimate leaves Fourier
decay of order $4n+2$ in dimension $4n$. For each momentum derivative
order the ratio of successive relative shell bounds tends to
$\exp(-d_\lambda/(2(n-1)))<1$. This proves existence of the jets
at fixed $\lambda$. There is no integration of the shell bound
or differentiation of a sector mean. A singleton may have nonzero
value in the sector. Fibers (4), Tempered (1) and the original
centering give precisely the integrability and vanishing integral
used in (5).

## The rows and the equation columns

[Sector identities §1](overlap_diagonal_density_charges_dec26.md)
passes the same contact coefficients to each sector.
[Null directions (5)–(8)](overlap_gap_ward_null_dec27.md)
makes the product depend on the sums of the level sources.
Consequently the same base coordinate occurs at every level.
The sector series has constant coefficient one. Applying the
derivation to its formal logarithm cancels untouched products,
leaving a linear equation with the same numerical right side.
No configuration Pfaffian enters a logarithm.

For the list budget $h=w'_I+s$, [Lift (1), (4)](overlap_gap_ward_lift_dec27.md)
gives output budget $h-k$ with $k$ profile derivatives, and
$h-1-l$ for the current before its $1+l$ derivatives. The linear
substitution includes the distinguished momentum. Degree $n$
therefore contributes in degree $n+k$ or vanishes. A negative
output budget keeps nothing. Each row uses finitely many such
operations. As an arithmetic check I doubled the weights, tested
both shifts on 25,256 admissible assignments including 1,191 negative
budgets, and checked the cutoff and band through degree 20 in all
530,376 cases.

For a base weight $\Delta=3$, incident budget $w_A=9/2$,
unraised inputs, $s=1/2$ and $k=0$, the output level is $j=1$.
A spectator of weight three gives $h=4$ and $w'_{v,I}=2$.
The difference of truncations retains degrees three and four.
Differentiating $e^{-u}$ supplies the minus sign in the insertion
of $v[1]-v[0]$. Dropping that insertion after subtraction would
lose both potential contacts.

## Simultaneous choice and locality

Independently, take the subspace of finitely supported real
coefficient vectors for which the corresponding combination of
sector coordinates is integrable. Integrate on that subspace
and extend linearly to all finitely supported vectors. Evaluation
on the unit vectors gives a single solution because each whole
row equals its prescribed constant almost everywhere. Each
singleton unit vector already lies in the subspace. Row-dependent
exceptional sets cause no intersection problem. The higher
coordinates need neither integrable representatives nor unique
extension values.

[Subtraction §1](overlap_gap_ward_subtraction_dec27.md) fixes
equivariant contacts on the original lists before passage to
the sectors. The level construction preserves this action.
For the row operator $A$ and actions $\rho,\sigma$ in (6),
$A\rho(g)u=\sigma(g)b=b$ for each group element $g$.
Reflection and conjugation with reversed order are real linear.
The zero singleton conditions are stable. Averaging the numerical
coefficients before exponentiation requires no charge invariance
of an individual vacuum.

Polynomials on the conserved plane give diagonal changes modulo
total derivatives. The inverse coordinate map spends at most the
weight drop on derivatives. Thus $\mathfrak d^\circ u=b^\circ$
cancels the numerical term in (7) beside every allowed exterior.
Only disjoint even blocks of size at least two occur. Factorization
on opposite reflection halves gives the original quadratic form
on changed words, independently of positivity of the extension.
[Measured](overlap_gap_ward_measured_dec27.md) and
[Ordered](overlap_joint_currents_ordered_dec28.md) use finitely many
fixed coefficients per list under their own hypotheses.

## Formal check and limits

I replayed the unchanged file in Lean 4.19.0 with `-j1 --trust=0`.
All six reports list only `propext`, `Classical.choice`, `Quot.sound`.
`homogeneous` checks truncation given the degree shift.
`restored` checks the difference before the insertion sign.
`extend_integral`, `simultaneous`, `centered`, `equivariant`
check the algebraic choice, finite combinations, centering and
finite group average given the stated hypotheses. The spectral
estimates, construction of the rows and physical application remain
written arguments. This review certifies no common direct integral
gap, raw gauge and gluino limits, or removal on a prescribed
complement suppressing all equation columns. It assigns no score.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
28 December 2026 UTC.
