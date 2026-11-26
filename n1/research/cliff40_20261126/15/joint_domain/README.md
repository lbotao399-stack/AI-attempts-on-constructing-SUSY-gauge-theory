# Joint mass-domain and supersymmetry-control continuation

26 November 2026, Asia/Shanghai. Wilson–Majorana. Issue #149, with B08,
C14 and C15 interfaces. This packet extends PR #166; its earlier
`joint_defect/` packet is unchanged.

**Accepted score: 40/100.** The user requested a contribution toward 41.
The separately checked [gate audit](gate_audit.md) identifies B08 as the
earliest uncompleted one-point obligation. The three results below remove
concrete local hypotheses, but do not yet construct the required
interacting critical trajectory in the physical-source domain.

## 1. Enlarge the actual repeated free operator's mass chart

The [complete proof](enlarged_free_mass_chart.md) replaces the old radius
`1/(2^20 pi^2)` by `1/64`, while retaining the same momentum tube,
all aliases, every spin/color coordinate and the exact contact covariance:

\[
 |m|<\frac1{64},\qquad
 \|\operatorname{Im}p\|_1<\frac1{2^{18}\pi^2},\qquad
 \|D_b(p;m)\|<9,
\]
\[
 \|[m^n]D_b(r;m)\|\le9\,64^n
       e^{-|r|_1/(2^{21}\pi^2)}.
\]

The centered weights give a small **complete** nonzero-alias sum near
the physical zero; the far region uses the covariance's positive
Hermitian part. The radius improves by the exact factor `16384 pi^2`.
For the original Ward cap and a ratio-three step,

\[
 |m|\le\frac1{2592}
 \quad\Longrightarrow\quad
 \left|\frac{3m}{1+m}\right|
 \le\frac3{2591}<\frac1{64}.
\]

This resolves the free-symbol domain mismatch for that whole cap on
one step. It does not assert a conditional fine gap or a bound for
the complete curved compensation at that radius. Both remain explicit
in the proof. The mass here is the current cover-symbol coordinate,
with the original microscopic mass and its exact composition retained.

## 2. Recenter the actual complete bare block at the same mass and law

The [same-law proof](complete_mass_recentering.md) uses the actual raw
centered average's strong inequality `I-Q^dagger Q <= 54W`. For every
compact gauge field and `|m| <= 1/108`, it proves

\[
 \operatorname{Re}D'(m)\ge\frac{3m}{1+m}I,
 \qquad
 \operatorname{Re}[D_W(m)-mQ^\dagger Q]\ge\frac12W.
\]

The second estimate is strengthened to `W` for nonnegative mass.
The exact normalized auxiliary kernel has precision `3/(1+m)` and
mean `(1+m)Q lambda/sqrt(3)`. Its changed scalar factor, extracted
coarse mass and opposite fine compensation multiply back to the entire
original density. The lifted fine matrix, Pfaffian, mixed source map,
source contact and normalized conditional gauge law are identical.

The complete existing exterior norm has row price

\[
 \frac{2(1+m)+\sqrt{1+m}}{\sqrt3}
 \le\frac{653}{216\sqrt3}<\frac74,
\]

and one full fermionic differential costs at most four. The additional
mass-derivative and averaging-map terms cancel, leaving the original
mass insertion and full Ward variation unchanged. The physical Wilson
supersymmetry defect remains the same; no new breaking is introduced
by this representation. All generated higher interactions remain.

## 3. Control the differentiated raw block in an actual small-field law

The [determinant proof](centered_pfaffian_hessian.md) retains every
derivative of the averaged paths. In the Pauli norm
`|a_e|^2=-2 tr_fund(a_e^2)` and the corresponding link square-sum norm,

\[
 |\partial_b\partial_a\log f|
 \le189936\|a\|_{\ell^2}\|b\|_{\ell^2},
 \qquad
 \|\operatorname{Hess}_{\phi}\log f(e^{g\phi}U^0)\|
 \le190800g^2.
\]

These hold on all compact fields and `|m| <= 1/108`, independently
of volume and direction-support size. The proof also supplies all
ordered derivatives and a two-set bound retaining both inverse legs.

There is an **actual-law** application: on the existing canonical
normalized 81-path gauge kernel's identity-background GOOD product
balls, the original pure-gauge coupling condition pays these matter
prices. With the complete centered-block Pfaffian and exact Haar
Jacobian included, the potential has Hessian at least `1/6816`, and
the normalized covariance has prefactor `13632` and spatial exponent
`1/6979584000`. All physical source coefficients can be inserted
coefficient by coefficient with their original weights.

That specified GOOD law differs from the October likelihood/prediction
law at arbitrary coarse backgrounds. Its boundary terms are retained.
No GOOD/full-compact partition comparison or later interacting
conditional mixing is inferred.

## Reproduction and review

From the repository root, with Python and `sympy>=1.13`:

```sh
python3 -I -B n1/research/cliff40_20261126/15/joint_domain/verify_enlarged_free_mass_chart.py
python3 -I -B n1/research/cliff40_20261126/15/joint_domain/verify_complete_mass_recentering.py
python3 -I -B n1/research/cliff40_20261126/15/joint_domain/verify_centered_hessian.py
```

Exact finite controls cover the analytic proof's rational margins,
complete 81-alias examples, centered moments and exact mass composition;
the complete 60-generator retained/original-source Schur matrix and
normalizing factors; and all 633 shortest paths, their 216 internal
links, full spin/color derivative constants and ordered partitions
through seven marks. Deliberately omitted contact, scalar and
compensation terms are detected. These finite controls do not replace
the written all-depth or all-field proofs.

The authors and separately tasked internal AI reviewers are recorded
in [work_packet.md](work_packet.md), [reviews](reviews), and
[verification.json](verification.json). These are internal AI reviews,
not external human refereeing or Lean formalization.

## The estimate still needed for 41

B08 needs the actual interacting zero-soft-mass trajectory, controlled
additive tuning, and the required locality and physical-source estimates
on that same trajectory. The free-domain improvement and same-law bare
reorganization do not prove the complete generated relevant coefficient,
its normalized mass response, or the opposite compensation small in the
next input norm. The GOOD covariance does not pay the rough complement
or the changing October conditional history. These remaining suppliers
must be established together; no score or acceptance criterion changes
in this continuation.
