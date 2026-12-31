# An extensive lower bound for the bare overlap mass deformation

**Proposition.** Let the lattice be the original periodic spatial, antiperiodic temporal adjoint \(SU(2)\) lattice with even side \(n\ge4\). Let \(D\) be its half-normalized overlap on the admitted gauge support, \(M_m=mI+(1-m)D\), and \(p_m(U)=\operatorname{Pf}(C M_m(U))\) with the original Berezin orientation. Let \(Z_n(m)\) be the integral of \(p_m\) against the original nonnegative, mass-independent gauge density, at the same inverse coupling and collar as \(Z_n(0)\). Then for \(0\le m\le1\),
\[
 Z_n(m)\ge \exp\left(\frac{12n^4m^2}{4096}\right)Z_n(0).
\]
In particular, at fixed physical side \(\ell\) with \(a=\ell/n\) and \(m=\mu a\) for fixed \(\mu>0\), the unrenormalized ratio \(Z_n(m)/Z_n(0)\) diverges at least as \(\exp(c\mu^2\ell^4/a^2)\). This concerns the raw partition ratio, not one after a mass-dependent vacuum-energy subtraction.

**Proof.** Put \(d=12n^4\). Denote by \(S_\mu\) the four actual covariant shifts on the full spin/color/site space (including the unit-modulus seam signs). The original Wilson matrix is
\[
 X=-I+\sum_{\mu=1}^4\left[I-\tfrac12(S_\mu+S_\mu^\dagger)
       +\tfrac12\gamma_\mu(S_\mu-S_\mu^\dagger)\right].
\]
The Euclidean spin matrices \(\gamma_\mu\) are Hermitian unitaries, and commute with the shifts, which are unitary. Thus \(\|X\|\le13\le16\), and
\[
 X-X^\dagger=\sum_\mu\gamma_\mu(S_\mu-S_\mu^\dagger).
\]
At each site, the eight signed nearest-neighbor destinations are distinct for \(n\ge3\). The corresponding matrix blocks are tensor products of \(\gamma_\mu\) and an adjoint \(SU(2)\) unitary, times a sign; each has squared Hilbert–Schmidt norm 12. Their disjoint ordered row-column positions imply
\[
 \|X-X^\dagger\|_{HS}^2=8d.
\]
This identity is gauge-independent; seam signs do not affect it.

On the admitted gap, write \(X=VA\) with \(A=(X^\dagger X)^{1/2}\) and \(V\) unitary. The half-normalized overlap is \(D=(I+V)/2\), since the spin grading commutes with Wilson Laplacians and anticommutes with each \(\gamma_\mu\), so \(X^\dagger=\gamma_5X\gamma_5\), \(H=\gamma_5X\) is Hermitian and \(H^2=X^\dagger X\), hence \(\gamma_5\operatorname{sign}(H)=X(X^\dagger X)^{-1/2}\). Using the ideal inequality for the Hilbert–Schmidt norm,
\[
 \|X-X^\dagger\|_{HS}
 =\|(V-I)A-A(V^\dagger-I)\|_{HS}
 \le2\|X\|\,\|V-I\|_{HS}.
\]
Also \(I-D^\dagger D=(2I-V-V^\dagger)/4\). Hence
\[
 \operatorname{Tr}(I-D^\dagger D)
 =\tfrac14\|V-I\|_{HS}^2\ge d/512.                 \tag{1}
\]
The Ginsparg–Wilson relation \(D^\dagger+D=2D^\dagger D\) yields
\[
 M_m^\dagger M_m=D^\dagger D+m^2(I-D^\dagger D).
\]
Write \(q_j\in[0,1]\) for the eigenvalues of \(D^\dagger D\). Where \(p_0>0\), each \(q_j>0\). Since \(C\) is unitary, the Pfaffian square identity and the original real positive orientation give
\[
 \log\frac{p_m}{p_0}
 =\frac14\sum_{j=1}^d\log\left(1+m^2\frac{1-q_j}{q_j}\right)
 \ge\frac{m^2}{8}\sum_{j=1}^d(1-q_j)
 \ge\frac{d m^2}{4096}.                           \tag{2}
\]
Here \(\log(1+x)\ge x/2\) for \(0\le x\le1\), applied after replacing \((1-q_j)/q_j\) by \(1-q_j\). At a massless zero mode \(p_0=0\), the undivided inequality \(p_m\ge\exp(dm^2/4096)p_0\) follows from \(p_m\ge0\). Thus the inequality holds everywhere on the original admitted support. Integrating with the same nonnegative gauge density proves the proposition. The original thermal massless partition integral is strictly positive. \(\square\)

## Source and verification

- Frozen original main commit 4f09814db59708457bc4fed099cb21d7f19f01a0, native n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean blob 9287938d111acdb9cd5f71a1e66870e27af6f243: advance, spinSeam, gammaSpin, adjColor, shift, wilsonLap, wilsonDiff, wilsonX, wilsonH, overlap, massive, slotCount_eq. The factor 1/2 in the difference cancels on taking X−X†. Native spinSeam is minus on all coordinate wraps; the original physical measure below specifies temporal-only. This proof uses only modulus-one seam signs and disjoint nearest-neighbor addresses; it holds directly with the actual time-only seam, and also with the native all-axis seam, without identifying these two regulator geometries. The physical sides are even; n=2 is excluded because +/− destinations coincide.
- Original n1/research/overlap_adjoint_20261205/measure_and_chiral.md blob 1fd51842e3580d4434ec28a75565c891257b1d13: §1 gives complete 12 per site, time antiperiodic and space periodic, C†C=1; §2 fixes the real Pf orientation Pf(C)=1 on even temporal extent; §3 gives chir·polarity unitary, p_m>0 for positive mass and p_0≥0, including all topological sectors by continuity at fixed gauge field. The original gauge collar has zero weight outside admitted gap support; original finite thermal identity supplies Z_n(0)>0 (measure §§1–3 and native donor Step03).
- B7 independent narrow ACCEPT 22:39 UTC: exact X−X† 8d Frobenius, gauge-independent norm bound, trace constant d/512, determinant fourth-root and log bound, undivided nonnegative extension at p_0=0, same gauge integral. The proof does not assert a native compiled theorem or a renormalized local-source bound. No positive U1/Overlap score change.

**Implication for retained-word estimates.** A mass \(m_N\) comparable to the lattice spacing cannot be used as an absolute raw vacuum-density majorant with a volume/depth-independent ratio \(Z_n(m_N)/Z_n(0)\). The obstruction is an extensive source-independent mass contribution. An actual matching vacuum scalar or a renormalized relative local-source estimate is required; replacing the original massless denominator by an independently normalized massive law would not prove that estimate.

Independent exact rational finite block audit (not theorem proof): `check_original_wilson_antihermitian_blocks.py`, SHA256 `d1f7f4eb0ae7363d8f29864195e6710e6b02e3cdda37c1ff3237ccce7fda3da5`. Original spin gamma entries, rational nontrivial SU(2)/adjoint orthogonal links, physical temporal-only and native all-axis seams, n=3,4,6. All per-site eight blocks distinct and each norm-square 12; six PASS total HS²=8d values 7776, 24576, 124416 for respective d=972,3072,15552 under both seam conventions. n=3 used only matrix identity test, not claim of original odd-volume Pf orientation.
