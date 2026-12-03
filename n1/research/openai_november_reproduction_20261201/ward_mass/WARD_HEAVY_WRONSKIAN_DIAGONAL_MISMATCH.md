# Joint heavy Ward sign from a normalized Wronskian and diagonal gap contrast

At the original heavy mass \(m=-1/2\) and \(t=N/3\), use the [folded contrast](WARD_HEAVY_SIGNED_CROSS_CONTRAST.md) with all electric and magnetic components and both coherent antiperiodic arcs. In that notation put
\[
 U=c_2,\quad V=c_1,\quad h=V/U,\quad d=b-a,\quad
 W=UG+VA,\quad T=U(e-m_B)+Vd,\quad q=W/U,\quad g=T/U .
\]
Assume \(U>0\) and \(|h|<1\) for the bound below. All readings are in the original normalized ensemble; \(P\) and \(\widehat\delta\) remain the original undivided determinants.

The complete two signs are controlled by the **same** diagonal mismatch \(g\):
\[
  2\widehat\delta/Z_N^2=W+T,\qquad
  2P/Z_N^2=dq-gA .
\]
Indeed the folded electric/full contractions give \(\tau_1=-e-x/2=(m_B-e-G)/2\) and \(\tau_2=-a+y/2=(A+d)/2\). The determinant and numerator follow by substitution. The common contrast error vanishes when \(e-m_B=-hd\); then \(P/\widehat\delta=d/U\) whenever \(W\ne0\). No equality of the two underlying sources or their complete spectra is required. The exact replay evaluates both contractions directly using 4,096 folded two-arc fixtures.

For a sign test with no separate measurement of \(A\), define
\[
 f=\sinh\!\left(\frac{\log[(1+h)/(1-h)]}{N-2t}\right).
\]
Set \(p_\pm=(U\pm V)/2\). The common physical midpoint law gives \(\partial_0^c p_+\le-p_+ f\) and \(\partial_0^c p_-\le p_- f\). To see this, in the positive-spin tilted law the variable \(y=\exp[-(N-2t)E]\) has mean \(p_-/p_+\). The function \((y^{-\alpha}-y^\alpha)/2\) is convex and \(y\) times it is concave for \(\alpha=1/(N-2t)\in(0,1)\); the centered derivative produces these two functions with opposite signs. Since \(\partial_0^c p_+=(A-G)/2\), \(\partial_0^c p_-=(-A-G)/2\), this is equivalent at fixed \(q\) to
\[
  -\frac{q}{1-h}\le A+Uf\le \frac{q}{1+h}.
\]
In particular \(q\ge0\). The original sufficient sign test from this interval is
\[
 q+g>0,\qquad
 d q+gUf+q\left(\frac{(g)_+}{1-h}
                       +\frac{(-g)_+}{1+h}\right)<0 .
\]
The two inequalities certify positive determinant and negative numerator, respectively. This is the optimum of the affine numerator over the stated Jensen interval, not over simultaneous constraints from the folded diagonals. If the folded first-moment boxes or a measured original slope narrow the interval, intersect the constraints before testing either sign. Equal-energy pairs do not contribute to \(a,b,e,m_B,G,A\) but must stay in the independently measured \(U,V\).

The remaining physical input is a same-history bound on \(g\) relative to \(q\), as well as control of \(d\) and \(h\) at the prescribed running coupling. A frozen gauge field need not obey the positive midpoint law. No unrestricted sign or score change follows from this reduction alone.

[Exact two-arc replay](check_heavy_ward_wronskian_diagonal_mismatch.mjs).
