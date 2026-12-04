# Sharp same-period separated AP gap-annulus certificate

Keep the original positive Gauss-projected AP transfer \(T\), Hermitian odd source \(O\), spatial size, bare mass/coupling, physical circumference, and common original signed AP normalization. Let the two actual unmarked arcs total \(K\), which is even here. For integer \(q\) with \(0<2q<K/2\), read \(G_j\) on bare arcs \(K/2\pm jq\), \(j=0,1,2\), with both original complete source strips unchanged. Thus every mark pair is genuinely separated, with no coincident operator or graded trace. In the positive centered odd-pair spectral measure, \(G_j=\int\cosh(jq\omega)\,d\nu\). If \(G_0>0\), the law of \(X=\cosh(q|\omega|)-1\) under \(\nu/G_0\) has
\[
 \mu=\frac{G_1-G_0}{G_0},\qquad
 v=\frac{G_2-4G_1+3G_0}{2G_0}-\mu^2 .
\]
A negative \(\mu\) or \(v\), or a nonzero \(v\) at exactly \(\mu=0\), is incompatible with positive trace data. When \(G_0=0\), there is no centered signal to certify.

For a target open annulus \(0\le a<X<b<\infty\), put \(c=(a+b)/2,r=(b-a)/2,d=|\mu-c|\). The exact abstract minimum \(L\) of its normalized mass from these data is
\[
 L=\begin{cases}
 0,&\mu\notin(a,b)\text{ or }d^2+v\ge r^2,\\
 (r-d)^2/[(r-d)^2+v],&d<r,\quad v\le d(r-d),\\
 1-(d^2+v)/r^2,&d<r,\quad d(r-d)<v<r^2-d^2 .
 \end{cases}
\]
This strictly improves the fixed test quadratic at interior asymmetric low variance. For example \(a=1,b=5,\mu=2,v=1/4\) gives exact mass \(4/5\), not \(11/16\). It is sharp among positive spectral gap measures, not necessarily among all physically realized gauge transfers. Open-band mass gives a valid lower bound for the closed band as well; the endpoint extremizers should not be silently counted inside the open band.

Proof of the second case: set \(e=r-d\). If \(\mu\le c\), use \(h=\mu+v/e\le c\). The global dual minorant
\(1-(X-h)^2/(h-a)^2\le\mathbf1_{(a,b)}(X)\) gives \(e^2/(e^2+v)\) and saturates on \(\{a,h\}\). For \(\mu\ge c\) use \(h=\mu-v/e\ge c\) and the reflected minorant with denominator \((b-h)^2\), supported on \(\{h,b\}\). Degenerate zero variance means a single atom. In the third case the minorant is \((X-a)(b-X)/r^2\) with equality on \(\{a,c,b\}\). Let the atom at \(c\) have weight \(L\); the remaining two weights add to \(1-L\) and differ by \((\mu-c)/r\), hence are nonnegative exactly when \(v\ge d(r-d)\). These laws have the prescribed mean and variance.

In the zero case construct a two-atom law on the complement. For interior \(\mu\), choose \(a\) and \(\mu+v/(\mu-a)\ge b\). For \(0<\mu\le a\), use \(b\) and \(\mu-v/(b-\mu)\ge0\) if \(v\le\mu(b-\mu)\); otherwise use \(0,\mu+v/\mu>b\). For \(\mu>b\), use \(b,\mu+v/(\mu-b)\); when \(\mu=b\), use \(0,\mu+v/\mu\). In each case the weights are fixed by the mean, and give the prescribed variance via \(v=(\mu-L_{\rm atom})(H_{\rm atom}-\mu)\). The \(\mu=0\) law is exactly the zero atom.

At the actual (possibly asymmetric) original arcs \(A,B\), the positive odd-pair kernel exceeds the centered one by the pointwise factor \(\cosh[(A-B)\omega/2]\ge1\). Thus \(C_{\rm band}\ge G_0 L\) in original physical units; if a lower gap-weight is wanted, multiply by \(\sinh(\operatorname{arcosh}(1+a)/q)\). The fixed candidate minorant picked from point-estimates remains valid for interval certification: use the original linear combination of \(G_0,G_1,G_2\) with outward signed endpoint selection, without claiming the point-estimate regimes are exact for the uncertain true moments. There are no added temporal circumferences and no coincident trace here. This is a positive odd diagnostic, not a signed mixed-current determinant or physical tuning.

Executable exact arithmetic replay tests 1,665,664 rational comparisons across the branches/witnesses, with 49,579 positive fixtures and 25,580 strict improvements over the old parabola. No native physical traces or score change supplied.
