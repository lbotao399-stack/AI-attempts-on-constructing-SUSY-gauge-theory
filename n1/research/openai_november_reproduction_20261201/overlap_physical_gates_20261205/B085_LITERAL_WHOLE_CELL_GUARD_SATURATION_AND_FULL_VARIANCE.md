# B08.5: the literal physical whole-cell guard saturates, leaving a positive full-guard variance test

Use the original admissible massless adjoint AP overlap, terminal \(b=N/M\) with fixed finite side \(M\), actual rooted \(Q=Q_b\), \(QQ^\dagger=I\), \(P=Q^\dagger Q\), \(F=I-P\), and original positive-body weight \(p_A=\operatorname{Pf}(C(D+\alpha P))\), \(\alpha\asymp b^{-1}\). The physical quadratic contact and gauge measure do not change. The auxiliary whole-cell guard \(E\) is the genuine one: every cell seeing a fine plaquette chord larger than \(c_0/b^2\) is bad, then the union is enlarged. We compare its pure-unretained diagnostic with a globally stabilized **diagnostic**, not a physical massive measure.

## Actual body law overwhelmingly has E=I at the physical scale

If a given cell is not initially bad, every plaquette lying wholly in its interior has chord at most \(d=c_0/b^2\). The selected independent class-plaquette set of the original running pressure proof has \(3(V-1)\) faces on the full \(V=N^4\) torus. Some translation of this fixed set places at least \(c b^4\) selected faces wholly inside the chosen cell: for each orientation the fraction of translations bringing a face inside is at least \(c b^4/V\), then average over translations. A translated set retains the same independent Haar integration statement. We only need a set for one cell at a time; no conditional independence among cells is required.

Keep the Wilson integrals for the selected faces outside this required group and replace each of the \(k\ge c b^4\) specified selected integrals by the cap integral \(O(d^3)\). The collar and unselected stripped factors are at most one. The original \(p_A\) is bounded above by \((1+\alpha)^{\operatorname{rank}P/2}\) by rank interlacing: at most \(\operatorname{rank}P\) singular values can exceed \(1\) and each is at most \(1+\alpha\). Also \(p_A\ge p_D\) on regular original \(D\) by accretivity of \(D^{-1}\) and determinant multiplication, and the inequality extends at the exact zeros in its positive orientation. Hence \(Z_A\ge Z_0\). The actual normalization from the original massless pressure gives for a specified nonbad cell
\[
 \Pr_A(\text{cell nonbad})
 \le e^{CV}(1+\beta)^6\,[\,\sqrt{1+\beta}\,d\,]^{3k}.
\]
The possible fixed-rank normalization factor is absorbed in \(e^{CV}\); retaining it gives \((1+\alpha)^{\operatorname{rank}P/2}\) explicitly. Since \(\beta=4\log N\), \(b=N/M\), \(k\gtrsim_M V\), and \(d=c_0/b^2\), the exponent is at most \(-c_M V\log N\) for large \(N\). Union over the fixed \(M^4\) cells proves \(\Pr_A(E\ne I)\le e^{-c'_M V\log N}\). In particular the exact previously selected whole-cell guard is not a small support geometry on typical physical histories.

This is an assertion in the full original body probability. Conditional on the coarse gauge variables the bad event need not be small on every fiber, but by Markov it has conditional probability at most \(e^{-c'_M V\log N/2}\) outside a set of coarse fibers of at most the same probability. Every original normalized stable contact is uniformly bounded; replacing \(E\) by \(I\) in such a diagnostic costs at most the stated probability times a fixed bound. The original near-zero pressure estimate \(h_\xi=O(b)\) likewise gives only \(O(b)e^{-c'_M V\log N}\) replacement error there if applied to the two eligible diagnostics separately, not a proof of \(h_\xi=o(b)\).

## A positive variance obstruction to full-guard reentry smallness

The globally defined \(E=I\) pure-unretained comparator is
\[
 A_F=D+\eta I+(\alpha-\eta)P.
\]
It is uniformly \(1/b\)-accretive on every history (\(\alpha,\eta>0\) comparable), before any inverse of \(D\) is taken. For the legitimate diagnostic choice \(\eta=\alpha\), put
\[
 G=\alpha Q(D+\alpha P)^{-1}Q^\dagger,\quad
 W=\alpha(D+\alpha I)^{-1},\quad G_F=Q W Q^\dagger .
\]
The exact original Ginsparg–Wilson contact identity on every nonzero original body fiber is
\[
 \Re G-G^\dagger G-\alpha(I-G)^\dagger(I-G)=0 .
\]
Indeed \(\Re A=D^\dagger D+\alpha P\) gives its two terms by applying \(A^{-1}Q^\dagger\); \(D A^{-1}Q^\dagger=Q^\dagger(I-G)\). This remains exact even when \(D\) has zeros captured by \(P\). The fine comparison \(W\) satisfies the same identity in full space. Compression and \(F=I-Q^\dagger Q\) therefore give
\[
 \Re G_F-G_F^\dagger G_F-\alpha(I-G_F)^\dagger(I-G_F)
   =(1+\alpha)QW^\dagger F W Q^\dagger.
\]
It is a genuine positive **retained-to-unretained variance** of the full diagnostic, on exactly the same fields. For any retained vector \(\nu_s\), both \(G,G_F\) are contractions. Subtract the identities, use Cauchy–Schwarz and the difference of squares of the two norms, to obtain
\[
 (1+\alpha)\|F W Q^\dagger\nu_s\|^2
 \le (3+4\alpha)\,\|\nu_s\|\ \|(G_F-G)\nu_s\|.
\]
No cancellation in the action can erase a strict lower on this nonnegative original-vacuum average. For example if an actual rough-body estimate gave \(\mathbb E_A\|F W Q^\dagger\nu_s\|^2\gtrsim\|\nu_s\|^2\) for original \(\nu_s\) of fixed norm, the original reentry would not be \(o(1)\) in RMS for this diagnostic. Conversely, if true reentry is \(o(1)\), this particular variance must vanish; vanishing variance alone is not a sufficiency claim. This supplies a direct positive actual-law test even though the original signed ratio and its denominator are untouched. Neither a typical variance lower nor the required ultrasoft upper is proved here. No B08.5 closure or score change.

The exact finite-field replay checks 58,224 full and compressed GW identities across 1,213 nonsingular original and diagnostic pivots, including fine zero cases. The physical probability comparison and norm inequality are analytic.
