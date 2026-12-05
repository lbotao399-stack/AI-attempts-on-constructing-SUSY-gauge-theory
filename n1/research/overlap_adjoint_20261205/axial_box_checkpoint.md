# Larger conditional massless boxes and the limit of local spectral repair

Issue #305; task `overlap-adjoint-20261205`; route `adjoint_overlap`;
milestones C14/C18. Human operator: Li Botao. Integration and explicit
contour constants: ChatGPT GPT-6 Astra Pro `/root`. Date: 5 December 2026,
Asia/Shanghai. Scientific input: main
`5a620493a0e5f4989ec6ce00855f7a285c111afc`.

The owner requests overlap at least 40 and no lower than Wilson--Majorana.
The unchanged canonical scores on this input are respectively `184/5 = 36.8`
and `1012/25 = 40.48`; the comparison target is therefore `1012/25`.
This packet establishes the following research results, with no scientific
status or scoring change.

## 1. Conditional normalization on larger fine boxes

[The full proof](relative_axial_box_source_bound.md) constructs a gauge
transformation equal to the identity on the boundary of the original box.
For two fields with the same boundary, the exact estimate is

\[
\sum_{e\ {\rm in\ the\ box}}\|V_e^g-(U_0)_e\|^2
\le70L^2[E_{\rm box}(V)+E_{\rm box}(U_0)],
\qquad E_{\rm box}(V)+E_{\rm box}(U_0)\le\frac1{16L^2}.
\]

The Wilson contour `|z-7|=13/2` gives the marked resolvent constant
`104(1+sqrt(2))`. On the reference exteriors specified in the proof,
the energy threshold is explicit:

\[
c_A=\min\left\{\frac1{115200},
 \frac1{3785600(3+2\sqrt2)A^2}\right\},
\qquad E_{\rm box}(U_0)\le\frac{c_A}{4L^2}.
\]

For the original terminal density and the original zero-mass vacuum,
the integral over every filling, including outgoing zero modes, obeys

\[
\int T_b\,d\mu_{\beta\mid\mathrm{ext}}
\le\left[1+\left(\frac{1+128A}{2}\right)^{r/2}\right]
\int p\,d\mu_{\beta\mid\mathrm{ext}},
\qquad\frac{L^6\log\beta}{\beta}\longrightarrow0.
\]

The source algebra domination already proved in the input extends this
inequality to every terminal coordinate coefficient and bounded fine-gauge
spectator. The physical source, its paths, the full single-Majorana
Pfaffian, all saturation sectors and the thermal seam are retained.
The preceding box theorem required `L^12 log(beta)/beta -> 0` and a
reference energy threshold with denominator `L^8`.

Proof: `/root/overlap_sources`. Distinct internal AI review:
[`/root/overlap_positivity`](relative_axial_box_source_review.md) and
[`/root/overlap_audit`](relative_axial_box_scope_review.md).

## 2. Why a small local filling cannot always supply that reference

[The repair obstruction](thermal_exterior_local_repair_obstruction.md)
uses an extended thermal zero-mode test spinor in the full operator.
If at most `M` gauge links differ from its flat reference, every admitted
filling satisfies

\[
\sigma_{\min}(D(V))
\le\frac{8\sqrt M}{(1+1/\sqrt2)N^2}.
\]

Whenever the outgoing matrix is invertible,

\[
\|D(V)^{-1}\|\ge\frac{(1+1/\sqrt2)N^2}{8\sqrt M}.
\]

Consequently the qualifying bound `||D(V)^(-1)|| <= AN` is impossible
on that exterior when

\[
M<\frac{(1+1/\sqrt2)^2N^2}{64A^2}.
\]

The proof also gives explicit open neighborhoods of such exteriors,
with supported fillings and positive finite-cutoff Haar volume. It does
not claim a probability lower bound uniform in the cutoff. This rules out
extending the conditional theorem to every exterior solely by local
refilling; it does not rule out the integrated C14 conclusion.

Proof: `/root/overlap_audit`, with the divided-difference bound contributed
by `/root`. Distinct [internal AI review](thermal_exterior_local_repair_obstruction_review.md):
`/root/overlap_sources`.

## 3. Verification and the remaining score obstruction

The exact rational checker covers four noncommuting SU(2) fixtures:
three widths `2,3,4` with a flat reference in a nontrivial gauge frame,
and one width `3` with curved noncommuting boundary data. It checks all
3,752 edges and 4,344 square faces, including all 864 curved reference
faces. These are finite checks supporting the stated identities, not
certificates for the asymptotic analytic estimates.

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_relative_axial_box.py
python3 -I -B n1/milestones/manage.py check
python3 -I -B coordination/manage.py check
```

The reviewers independently replayed the source checker. The milestone
validator still gives `adjoint_overlap = 36.8`, `wilson_majorana = 40.48`.
The coordination validator preserves its pinned assessment. A publication
receipt records the actual input, file hashes and final validation outputs.

C14 still requires control of the normalized source integral on the
complementary exteriors, or a uniform positive probability for the qualifying
exterior event under the complete terminal law sufficient for the existing
conditional comparison. C18 additionally requires that normalization control
through the actual induction. Neither is proved here, so the requested
40/40.48 threshold remains unmet. The ledger, criteria, weights and all
route assessments are unchanged. Keep Issue #305 open.
