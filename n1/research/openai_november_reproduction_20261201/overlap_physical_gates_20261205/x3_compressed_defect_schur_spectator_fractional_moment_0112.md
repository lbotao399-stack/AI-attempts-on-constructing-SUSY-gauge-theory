# X3: an actual after-block defect-pin fractional moment criterion

Draft positive-mass reduction. The measure is the original gauge law times its physical Pfaffian, not a newly weighted high-block ensemble.

Fix the selected chirality, positive physical mass \(m\), and admissible bounded-cell retained rows. Let \(C=R H_m^- R|_{\operatorname{ran}R}>0\) be the actual high block of \(H_m^-=H_m|_-\). Let \(J=1_{\mathcal B}R\) map into the original defect-site space, where \(\mathcal B\) is the set supporting the positive localized high penalty. Choose \(c>0\) as for the gapped auxiliary high inverse and put
\[
 T=C+cJ^\dagger J,\qquad L=I-cJT^{-1}J^\dagger .
\]
These operators are quaternionic on the respective compatible spaces. The determinant lemma and Woodbury identity give, exactly,
\[
 \det_{\mathbb H} C=\det_{\mathbb H}T\det_{\mathbb H}L,\qquad
 JC^{-1}J^\dagger=(L^{-1}-I)/c.
\]
Positivity of \(L\) follows from \(I+cJC^{-1}J^\dagger=L^{-1}\); in particular \(0<L\le I\). Using determinants over quaternionic spectral multiplicities is legitimate for these positive operators by squaring to complex determinants and selecting the positive square root.

Write \(H_{\rm coarse}\) for the genuine complementary Schur block from the original \(H_m^-\). Its determinant multiplies the high determinant, rather than being included in the definition of \(C\). For a rank-one compatible quaternionic defect slot \(i\), let \(a_i\) be the scalar Schur complement of \(L\) over its other slots. Then \((L^{-1})_{ii}=a_i^{-1}\), and the original positive-mass conditional law on an actual gauge fiber can be written as proportional to \(a_i\,d\nu_i\), where \(\nu_i\) contains the untouched original Wilson/collar factors and
\[
 m^{i_{\mathbb H}(U)}\,\det_{\mathbb H}H_{\rm coarse}\,
 \det_{\mathbb H}T\,\det_{\mathbb H}L_{\widehat i}.
\]
Here \(i_{\mathbb H}=q_+-q_-\), with positive degrees in the full physical mass polynomial after restoring the negative-chirality exact null factors. This identity is valid for either index sign at fixed \(m>0\). The insertion of \(T\) and \(L\) has not discarded the retained Schur interaction or any sector weight.

For \(0<p\le1\), with \(\nu_i\) normalized at fixed exterior,
\[
 E_{\rm original}(a_i^{-p}\mid{\rm ext})
  =\frac{E_{\nu_i}(a_i^{1-p})}{E_{\nu_i}a_i}
  \le (E_{\nu_i}a_i)^{-p}.
\]
Thus a fixed spectator probability of \(a_i\ge c_0\beta^{-q}\) would give a conditional \(O(\beta^{qp})\) inverse fractional moment. The spectator is the actual deleted-\(a_i\) law described above, not bare Haar times a staple density. The defect set and the active-slot labels must be fixed over the conditioned edits, for example by an exterior-measurable dominating set; if the set changes, this conditional argument cannot be invoked simply by freezing its value after the fact.

If the full estimate is established with expected \(O(V/\beta)\) active sites and finitely many slots per site, the tower rule yields an \(O(V)\) expected fractional defect budget when \(qp\le1\). By the compressed-high recurrence, local fractional inverse bounds on true defect sites suffice to bound the fraction of bad high-block anchors; this does not bound the coarse inverse contribution or the full \(p=1\) soft count. Only the conditional algebra and sufficient criterion are proved here. No native spectator probability or active-set conditioning is claimed.
