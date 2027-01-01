# Identifying the true cutoff integral on an open coarse ball

[Two-link law](TREEHAAR.md) · [Translated integral](BOXRESPONSE.md) · [Verification](VERIFY.md)

Write \(S_W=\sum_p(1-\operatorname{Re}\operatorname{tr}U_p/2)\).
The input in [`Paper.Target`](VERIFY.md) quantifies existentially over
`IsCutoff`. The statement here is for a class of sufficiently narrow
cutoffs, with [existence proved](ChargeLimit/SealSetup.lean). A single
choice works for **all** periods and couplings. An auxiliary action
bound at cutoff parameter zero sets the outer radius before the
physical cutoff is selected. The auxiliary cutoff has no place
in the integrand.

Let \(Y(A)\) be the optimal tree lift in real coordinates and let
\(E\) insert free angles by zero extension. Define
\[
 Q_r(X)=\int_{[-r,r)^{135N^4}}
 \exp(-\mathcal E_\beta(X+Eu))
 \prod_{p} c(U_p(X+Eu))\,du
\]
where \(\mathcal E_\beta=\beta S_W-\sum_e\log\cos X_{e,2}\), with
the sum over free links and the middle Euler angle numbered from one.
[`Fit.uniform`](ChargeLimit/SealUniform.lean) provides
\(\delta>0\) and for each \(N\) a constant \(D_N>0\) such that
for every real \(\beta\) and every \(\|A\|_\infty<\delta\),
\[
 0<\rho_{\beta,c}(\operatorname{lift}(A,1))
    =e^{\beta\#\mathrm{faces}}D_N Q_r(Y(A)).
\]
Here \(\rho\) is `TreeHaar.density`, the pure Wilson marginal of the
literal two-link map. The equality uses the following facts.

* [On the support](ChargeLimit/SealSupport.lean), each elementary
  plaquette has chord at most \(\eta\). If coarse links obey the
  same bound, [the rooted field](ChargeLimit/SealForest.lean) has
  chord at most \(25\eta\) at each fine edge. This bound uses only
  one cell and does not deteriorate with volume.
* The [single Haar window](ChargeLimit/SealChoice.lean) covers the
  support with all free inverse angles in the half-radius cube.
  [Repacking](ChargeLimit/SealVolume.lean) preserves Lebesgue measure
  exactly. The [translation identity](ChargeLimit/SealTranslate.lean)
  uses the entire support collar. No derivative of a moving boundary
  is dropped.
* [`Fit.integrate`](ChargeLimit/SealExact.lean) works on every rooted
  extension with free sup norm at most \(r/2\). [`Fit.width`](ChargeLimit/SealRadius.lean)
  gives the claimed neighborhood for the minimizing linear extension.
  [Positivity](ChargeLimit/SealInterior.lean) uses a smaller plateau of
  the actual product.

[`Fit.frechet`](ChargeLimit/SealFrechet.lean) identifies the full mixed
derivative of \(-\log\rho\) at zero in these coarse coordinates.
Subtracting \(\beta H_{S_W}(0)[Y(A),Y(B)]\) gives `BoxLaw.actual`,
equal to [`correction`](ChargeLimit/SealForm.lean) computed using
\(-\log Q_r\). The first derivative vanishes for \(\beta>0\).
[`Fit.coefficient`](ChargeLimit/SealCoefficient.lean) identifies
the diagonal with the independently defined quadratic secant limit
for any rooted extension. In physical units,
\[
  \tfrac12\,\mathrm{actual}(A,A)
   = \tfrac\beta4
       [\mathrm{Thermal.Model.coefficient}(\operatorname{lift} A)
          -\mathrm{Tree.effective}(A)/4].
\]
This step is an identity. The separate estimate needed for transferring
locality from \(Z_r\) to \(Q_r\) must control derivatives of the
cutoff product as well as the change of normalizer.
