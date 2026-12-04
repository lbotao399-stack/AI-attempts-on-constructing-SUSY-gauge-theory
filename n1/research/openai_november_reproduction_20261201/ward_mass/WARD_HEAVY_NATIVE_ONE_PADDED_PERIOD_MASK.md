# One-padded-period AP certificate for a physical midpoint mask

This is an exact reduced input protocol for WARD_NATIVE_FILTERED_SOURCE_MASK.md and WARD_HEAVY_NATIVE_FILTERED_PHYSICAL_SLICE.md. Keep the physical positive Wilson–Majorana AP transfer, the original signed \(Z_N\), the complete two-step coherent Ward marks, fixed spatial \(N^3\), bare parameters \(m,\beta\), and original unpadded arc powers. The selected omission \(E\) must be a true positive slice effect, not a sharp temporal kinetic convolution. Define the original source map \(V\) into Hilbert–Schmidt amplitudes; let \(S\) be the positive contraction given by right multiplication by \((T/L)^d\), with a certified \(L\ge\|T\|\), integer \(d>0\), and \(W=SV\). Left multiplication works with the corresponding placements. Write
\[
 G=V^\dagger V,\qquad B=W^\dagger W,\qquad D=W^\dagger E W,\qquad J=V^\dagger E V .
\]
Only **one padded temporal circumference** \(N_t=N+2d\) is needed: both \(B\) and \(D\) are traces at that geometry, which differ only by the local spatial slice effect. The unmasked baseline gives \(G\). The intermediate \(N_t=N+d\) read giving \(C=W^\dagger V\) is optional, useful if the reduced certificate is inconclusive.

## Exact abstract matrix cone, with no measured overlap

Optimize over \(J\), Hermitian \(C\) and arbitrary \(M\) subject to
\[
  B\preceq C,\qquad
  0\preceq
  \begin{pmatrix}J&M^\dagger\\M&D\end{pmatrix}
  \preceq
  \begin{pmatrix}G&C\\ C&B\end{pmatrix}.
\]
These are necessary, since \(C=V^\dagger S V\), \(B=V^\dagger S^2 V\), and \(S^2\preceq S\). They are also sufficient for the exact abstract problem of a positive contractive filter and effect, without postulating that every completion is physically a local mask or actual transfer power.

For sufficiency, restrict to \(\operatorname{ran}G\) and normalize \(G=I\) there. Indeed the total block Gram forces \(C\) to kill \(\ker G\), then \(0\preceq B\preceq C\) forces \(B\) to kill it too. The normalized matrices \(X=C,Y=B\) satisfy \(X^2\preceq Y\preceq X\). Thus \(0\preceq X\preceq I\) and \(K=(Y-X^2)^{1/2}\) obeys \(K^2\preceq X(I-X)\). A positive contraction with top-left block \(X\) and off-diagonal \(K\) is
\[
 S_0=\begin{pmatrix}X&K\\K&KX^+K\end{pmatrix}.
\]
Both Schur complements are valid also on singular support: \(K\) kills \(\ker X\) and \(\ker(I-X)\), and \(K[X^++(I-X)^+]K\preceq I\) on the relevant support because \(K^2\preceq X(I-X)\). The coordinate inclusion \(V_0\) has \(V_0^\dagger S_0 V_0=X\) and \(V_0^\dagger S_0^2 V_0=Y\). Undo normalization with \(G^{1/2}\). The joint Gram of \([V,W]\) now has the stipulated blocks. The dominated form of the first matrix in the constraint descends to its joint range (it kills the joint Gram kernel) and represents a positive contraction \(E\) there. Extending it by zero gives the required effect. This argument is independent of spatial geometry and does not need \([E,S]=0\).

## Closed certificate requiring only well-conditioned Loewner tests

Suppose certified data establish \(B\succeq\rho G\) and \(D\preceq eB\) with \(\rho,e\in[0,1]\). Since \(C\) kills \(\ker B\) (the total block is positive), on its support \(C=B+F,\ F\succeq0\) and
\[
 C B^+ C=B+2F+F B^+ F\succeq B.
\]
The exact refitted residual against the span of \(W\) is therefore at most \(G-B\preceq(1-\rho)G\), without reading \(C\). Apply the angular estimate in WARD_NATIVE_ARC_MIDPOINT_RELATIVE_TAIL.md, with actual compressed \(\epsilon\le e\). If \(e<\rho\) it yields the simple sufficient bound
\[
  J\preceq
   \left(\sqrt{\rho e}+\sqrt{(1-\rho)(1-e)}\right)^2 G.
\]
If \(e\ge\rho\), use \(J\preceq G\). Neither test requires numerical pseudoinverse of an approximately singular source Gram. Any certified physical envelope \(D\preceq D^++\delta B\) can be used directly here. Compute or bound \(\rho\) from the observed padded retention before investing in the event insertion. If all-directions \(\rho\) is too small, optimize the matrix cone in the intended Ward coefficient direction or restore \(C\).

This one-direction fallback is itself sharp in the abstract problem. For nonzero \(G_v=v^\dagger Gv\), set \(\rho=B_v/G_v\) and \(e=D_v/B_v\) if \(B_v>0\). The normalized overlap of the two amplitudes is at least \(\sqrt\rho\); it is attained by an abstract projection \(S\) with \(W=S V\), so \(C_v=B_v\). The exact effect maxima and minima from the standard two-vector effect problem are then
\[
 \begin{split}
 U&=\begin{cases}
 1 & e\ge\rho,\\
 (\sqrt{\rho e}+\sqrt{(1-\rho)(1-e)})^2 & e<\rho,
 \end{cases}\\
 L_0&=(\sqrt{\rho e}-\sqrt{(1-\rho)(1-e)})_+^2.
 \end{split}
\]
Both extrema occur at minimum overlap, since the upper endpoint is nonincreasing and the lower endpoint nondecreasing in the allowed overlap. For \(B_v=0<G_v\) the abstract interval remains \([0,1]\). The extremal abstract filter may have a kernel; this is a sharp relaxation even if a strict physical transfer has none. In particular no better bound can be claimed from \(G_v,B_v,D_v\) alone with positivity as the only operator information.

## Implementation on the original AP rectangle

For \(N=36,d=1\) and **long-arm** filtering: use unmarked lengths \(22,10\) for the usual \(N_t=36\) geometry and \(24,10\) for the **even** padded \(N_t=38\) geometry. Keep strip centers \(2,14\); the padded effect is at slice \(27\). Thus the read of the odd \(N_t=37\) geometry and any odd temporal coloring support are not needed for this first certificate (the rectangular indexing is still essential). \(B,D\) can be co-read from a common period-38 integration by using the masked and unmasked operators; carry the same \(Z_{38}/(Z_{36}L^2)\) factor if readings are per-period normalized. An original positive AP vacuum trace gives a certified upper bound on \(\|T\|\) usable as \(L\): one valid choice is the smaller of the outward bounds \((Z_{36}^{\rm upper})^{1/36},(Z_{38}^{\rm upper})^{1/38}\), since \(\|T\|^k\le Z(k)\). Use a tighter \(L\) if certified, since rescaling affects the retained ratio \(\rho\) when \(C\) is omitted. For the **short** arm at \(d=1\), use centers \(2,16\) and effect at slice \(9\). No time-site AP sign is applied to gauge multipliers. If direct physical \(J\) is already cheaper to certify, use that; this protocol reduces the cost of the filtered-source route, not the direct trace.

Independent replay passed 48,263 exact integer noncommutative Gram and scalar projection/complement comparisons. No physical \(G,B,D\) values, unrestricted Ward sign, or score increment follows from the protocol alone.
