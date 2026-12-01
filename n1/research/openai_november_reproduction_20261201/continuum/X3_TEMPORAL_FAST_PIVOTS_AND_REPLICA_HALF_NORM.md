# Actual temporal fast pivots and the remaining reflected-box norm

Original one-Majorana Wilson transfer, as in #268 and
x3_local_soft_high_travel_half_norm.md. This note tests whether
positive temporal fast pivots suffice for the near-pole AP half norm.
They do exist exactly for the spatial singular high subspace.
All unresolved sign and source information remains in the low
Schur block and a same-mass normalized open-kernel comparison.
No independent absolute reweighting is made.

## 1. Positive relative Pfaffians on every actual fast time prefix

Use the actual skew matrix \(A=CD\) with \(D=B-U_t\), \(B\)
time-diagonal as in the native EOM packet, and \(A_0=CB\).
Work at a real mass \(|m|\le M/\beta\) and original real seams.
The left singular projection on each time slice is
\(P_H=1_{\{A_0A_0^\dagger\ge s^2\}}\), \(s=1+\kappa/\beta\).
Use complete even-dimensional singular pairs. In a unitary frame
of this left subspace, restrict a skew matrix \(A\) by the
congruence \(U_H^\dagger A\bar U_H\), not a similarity.
For any set of full time slices I (not just a prefix), restrict
the high subspace to I, obtaining \(A_{H,I}\), \(A_{0,H,I}\).
Its \(A_{0,H,I}\) inverse is bounded by \(s^{-1}\), and the
compressed temporal shift satisfies
\(\|A_{H,I}-A_{0,H,I}\|\le1\). The Neumann estimate gives
\[
  \|(A_{0,H,I}+t[A_{H,I}-A_{0,H,I}])^{-1}\|
      \le (s-t)^{-1},\qquad 0\le t\le1 .                      \tag{1}
\]
This also covers a box cut crossing no full temporal seam.
The projection may depend on the entire spatial slice; no
polylog spatial-locality claim for this hard projection is made.
Slot-locality of the previously constructed soft mark is separate.

**Reality of the relative Pfaffian.** In the original charge/spin
convention \(C\) is unitary skew, \(D^T=C D C^{-1}\),
\(D^\dagger=\gamma_5 D\gamma_5\), and
\(\gamma_5^T C=C\gamma_5\). Thus \(\bar A=S A S^T\), where
\(S=\gamma_5 C^{-1}\) is a fixed unitary skew matrix. The same
identity holds for \(A_0\) and the temporal interpolation.
In particular \(\overline{A_0A_0^\dagger}
=S(A_0A_0^\dagger)S^\dagger\), so the left high projection,
with any full time restriction I, satisfies
\(S P_{H,I}S^\dagger=\bar P_{H,I}\).
Consequently \(S_I=U_{H,I}^T S U_{H,I}\) is unitary skew and
\(\overline{A_{H,I}(t)}=S_I A_{H,I}(t)S_I^T\) in the
chosen congruence frame. Pfaffian conjugation gives the same
unit-modulus phase \(\det(S_I)\) for all times t in the
interpolation. Therefore
\[
       \frac{\operatorname{Pf}A_{H,I}(t)}
            {\operatorname{Pf}A_{0,H,I}}>0                     \tag{2}
\]
since the ratio is real, starts at one and is nonzero by (1).
The ratio does not depend on the determinant phase of the
basis of the high space. Empty high slices contribute one.

This gives exact chronological elimination with positive
**relative** oriented Pfaffian on each fast pivot: the Pfaffian
of the next high pivot is the ratio of consecutive prefix
Pfaffians. Divide it by the corresponding unperturbed slice
Pfaffian to make it positive. Its inverse is a boundary block
of the inverse of the high prefix, hence has the bound (1).
These are Gaussian Pfaffian pivots, not positivity of a
conditional fieldwise vacuum law. Temporal spin projectors,
original seams, and signed low channel are intact.

## 2. Exact endpoint/source formula; where the sign goes

On the full high/low split write
\[
 A=\begin{pmatrix}A_H&R\\-R^T&A_L\end{pmatrix},\qquad
 {\cal S}=A_L+R^T A_H^{-1}R .
\]
The high/low mixing R comes only from the original temporal
shift, so \(\|R\|\le1\). Pfaffian elimination gives
\(\operatorname{Pf}A=\operatorname{Pf}A_H\,\operatorname{Pf}{\cal S}\),
up to the common basis phase of the original area orientation.
For two literal linear Berezin endpoint rows u,v, including
the exact electric and magnetic source coefficients, the
undivided source in that frame is
\[
 \operatorname{Pf}A_H\Big[
      \operatorname{Pf}{\cal S}\ u_H^T A_H^{-1}v_H
       + (u_L+R^T A_H^{-1}u_H)^T\,\mathscr C({\cal S})\,
                            (v_L+R^T A_H^{-1}v_H)
 \Big] .                                                     \tag{3}
\]
Here the cofactor matrix and ordering carry the same sign
as the original source. This formula follows by the upper
triangular congruence with off-diagonal \(A_H^{-1}R\),
and extends through singular \({\cal S}\) without division by
its Pfaffian. In particular source terms do not disappear on
a low kernel. The effective low rows have norms at most
\((1+\beta/\kappa)\) times their original row norms.
Between temporal slots a distance d apart, the direct high
block has norm at most
\[
        (s-1)^{-1}\,s^{-d}
\]
from the time-local high Neumann expansion; it has no winding
term at orders below the true shortest time distance.
This suppresses a direct high line but does not make
\(\operatorname{Pf}{\cal S}\) nonnegative or bounded relative
to the original Z. In particular using (3) with absolute
low coefficients would return the missing arithmetic of the
low signed mass, not prove the desired normalized bound.

## 3. A computable AP diagonal comparator, not an automatic bound

Use the actual polylogarithmic positive-time gauge box B
of the soft high-travel mark, in the strict half. Let \(g\)
be its frozen internal gauge links; Haar \(dg\) is normalized.
For every unit row at an admitted Berezin label of the box,
integrate the rest of the open half against its actual
half-amplitude, with the native coherent insertion. This
defines the linear map \(\Phi(g)\) from the local row space
to Hilbert–Schmidt maps between the two physical cut spaces,
dividing each half-amplitude by \(\sqrt Z\). Gauge cut
projections are retained. Individual unit rows are open
color/spin labels before the covariant contraction;
freeze the box gauges away from the Gauss cuts and restore
the literal gauge-invariant coefficient when taking the
linear combination. At fixed gauges, use the native
unprojected interior coherent kernels with Gauss projection
at the two cuts, not a separate singlet projection between
each open unit-row and its gauge coefficients. Such an
extra projection would kill charged intermediate pieces.
The fixed gauges lie strictly away from the cut convolution,
which is split exactly as in the unconditioned Gram proof. Conditioning is equivalent to inserting
the same arbitrary bounded half-box multipliers in the
open amplitude; existence of the conditional finite-volume
kernel follows directly by integrating the original compact
kernel entries outside the box. The reflected labels carry
the exact coherent reflection and its electric orientation.
Thus the rectangular original two-box cofactor after
outside integration is the **Gram kernel**
\[
                    {\cal C}_{\cal B}(g,h)=
                         \Phi(g)^\dagger\Phi(h)               \tag{4}
\]
in a concomitantly reflected signed spin basis. Equivalently
test the kernel against arbitrary bounded row functions of
g and h first and use the exact ordinary AP trace of the
two open halves. Any canonical fixed unitary reflection
matrix on row labels can be included without changing
operator norms. This does not assert pointwise nonnegativity
of each non-diagonal kernel.

For any positive reference density \(\rho(g)\) with
\(\int\rho\,dg=1\),
\[
  M_{\cal B}\le\left(\int\|\Phi(g)\|_{\rm op}\,dg\right)^2
    \le \int \frac{\|\Phi(g)\|_{\rm op}^2}{\rho(g)}\,dg
    \le \sum_i\int \frac{\|\Phi(g)e_i\|_{\rm HS}^2}{\rho(g)}\,dg .
                                                               \tag{5}
\]
The last expression is **locked only on the internal
gauge box**: it is the physical reflected norm with
the same g in the two halves, weighted by \(1/\rho\);
the external halves are independently integrated, with
the original common signed Z. For a single actual source
control, replace the row sum by the corresponding normalized
divided test direction where available. Formula (5) shows
what a replica-locked or same-boundary comparison must
actually estimate. If this locked cost is \(O(N^u)\) for
a suitable useful \(\rho\) on the chosen polylog boxes,
it pays (5) of the earlier soft packet and removes the high
mode in the physical AP norm. Such a bound is not derived
here. In general (2) alone does not supply it.

## 4. Precise failure of a simple pointwise norm proof

There is no inequality \(\|G_1 J G_2\|_{\rm HS}\le
\|J\|\|G_1G_2\|_{\rm HS}\) for products of positive canonical
Fock densities, even with one bounded odd pin. The one-mode
canonical density with scalar spatial block b and zero pair
shear is \(F_b=\det(b)\Gamma(b^{-1})=\operatorname{diag}(b,1)\).
Let \(r=1-\mu/\beta\), \(\mu>0\) fixed, \(\beta>\mu\), and use
the products \(G_1=F_r^k,\ G_2=F_{r^{-1}}^k\).
The original one-mode creation-plus-annihilation pin
\(J=c+c^\dagger\) has norm one and odd parity. Nevertheless
\[
  \|G_1G_2\|_{\rm HS}^2=2,\qquad
  \|G_1JG_2\|_{\rm HS}^2=r^{2k}+r^{-2k}.
\]
This grows at rate \(2\mu k/\beta+O(k/\beta^2)\) in the
log. Multiplying the row by a supposed \(q^k\) contraction
of comparable weak-coupling size need not make the normalized
marked norm small. This is a counterexample to the
pointwise operator-norm inference using canonical
positive slice factors; it is **not** a negative result
for the original interacting normalized gauge integral.
In addition the elementary temporal walk decomposition
takes up to \(2^k\) triangle terms before confronting
ordered gauge-dependent slices, as recorded in the soft
packet. Neither shortcut is a valid substitute for (5).

### Closest targeted X3 lower

Rather than estimate operator TV for every endpoint row,
pick one true normalized low-mode trial on exactly the
same AP configuration and physical scale. In (4) retain
only the single mixed direction pairing its actual half
amplitude with the local high probe; the exact disjoint
EOM removes contacts and explicit raw \(N^{-Q}\) is already
available. A bound on that **one signed mixed amplitude**
plus a positive limit of its low Schur-marked term in (3)
would yield an actual original-current floor by the AP
Gram Cauchy inequality. Positive high pivots, unmarked
locked norms, and a count of small Euclidean singular
values do not prove either signed estimate. This locates
the next calculation at the same-mass low Schur boundary
response without assuming a global \(F_1/Z\) bound or
a subpole gap. No score increment.
