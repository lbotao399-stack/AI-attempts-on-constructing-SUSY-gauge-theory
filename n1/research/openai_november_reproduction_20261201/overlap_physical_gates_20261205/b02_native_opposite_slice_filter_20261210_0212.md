# Native opposite-slice source: exponential hard/soft split in the normalized mixed determinant

The background here is any actually admitted adjoint overlap field. The temporal seam is the literal AP seam and the measure/source do not change. Work first on the invertible sector; the actual rank-four zero contribution to the mixed pressure is separate and unchanged.

Let \(L=\Gamma_5 D\), \(H=(L^2+u^2)^{-1}\), and \(0<u\le1\). Let \(T_\pm\) be the actual terminal columns, with bounded operator norms and disjoint supports \(S_\pm\) at temporal distance \(d\); the rank is fixed. The normalized cross contraction of the genuine determinant block is
\[
 K=(1+sT_+^*L^{-2}T_+)^{-1/2}
       \sqrt{st}\,T_+^*L^{-2}T_-
      (1+tT_-^*L^{-2}T_-)^{-1/2}.
\]
Write the two positive one-side factors as \(f_\pm\), as in the finite Schur formula. The loss term is \(p_0 f_+ f_-[1-\det(1-K^*K)^{1/4}]\).

Because the true gapped Wilson sign makes \(L\) uniformly exponentially local, conjugation by \(e^{c u\,{\rm dist}(\cdot,S_-)}\) changes \(L\) by at most \(u/2\) in operator norm for a fixed sufficiently small \(c>0\). The conjugated \((L\pm iu)^{-1}\) have norm at most \(2/u\); the resolvent difference therefore gives a bound \(2/u^2\) on the conjugated \(H\). All constants are background-independent; there is no decay assertion for the unregularized inverse. The exact scalar telescoping identity gives
\[
 L^{-2}=\sum_{j=0}^{k-1}u^{2j}H^{j+1}+(u^2H)^k L^{-2}.
\]
The first term's cross block is at most \(C u^{-2} 2^k e^{-cud}\), summing the conjugated geometric bound. In the second term, restrict to \(|L|>u\): its norm is at most \(2^{-k}u^{-2}\). Choose \(k=\lfloor c ud/(2\log 2)\rfloor\) when this is at least one. For all other \(ud\) take \(k=1\) and adjust constants. Put
\[
 F_{\rm soft}=1_{\{|L|\le u\}}(u^2H)^k L^{-2}.
\]
Thus the **cross block only** differs from that of the real low-spectrum filter by
\[
 \big\|T_+^*(L^{-2}-F_{\rm soft})T_-\big\|
 \le C u^{-2} e^{-c'ud}.
\]
The apparently nonlocal sharp projection is only used after the exponentially localized analytic portion has been removed; no exponential locality of a sharp projector is assumed.

Let \(K_{\rm soft}\) be the preceding normalized cross contraction with \(F_{\rm soft}\) in the off-diagonal numerator and **the original denominators unchanged**. Since \(0\le F_{\rm soft}\le L^{-2}\), normalized Cauchy–Schwarz gives \(\|K_{\rm soft}\|\le1\), as for \(K\). The denominators have norm at most one. Hence
\[
 \|K-K_{\rm soft}\|\le C\sqrt{st}\,u^{-2}e^{-c'ud}.
\]
On the compact contraction ball in fixed rank, the determinant polynomial is Lipschitz and nonnegative for \(1-K^*K\); the scalar fourth root is \(1/4\)-Hölder on \([0,1]\). Replacing \(K\) by \(K_{\rm soft}\) in the **dimensionless** loss factor costs at most \(C(\sqrt{st}\,u^{-2}e^{-c'ud})^{1/4}\). For physical time separation \(d\asymp N\), \(s,t\asymp N^{-2}\), and \(u=\beta^\gamma/N\) for fixed \(\gamma>0\), this error is exponentially small in \(\beta^\gamma\), with a factor \(\beta^{-\gamma/2}\). This is pointwise for the true normalized cross block in rough admissible fields.

The full pressure still carries \(p_0 f_+ f_-\) and the source-only higher-null sectors must be treated by their original formulas. Nothing here bounds the original weighted filtered low Gram or lets one drop an unbounded prefactor in the functional integral. Thus the hard error has been separated without passing B02.
