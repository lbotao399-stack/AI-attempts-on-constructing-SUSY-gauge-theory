# All lowest trace-pair current contacts in the original physical law

This extends the exact same-trace sign result and two-scalar conversion in U12-actual-standard-trace-pair-contact-exact-coefficient-and-original-scheme-two-scalar-conversion-dec30.md (20:03:59). Same source pins: original main4f1e0a9942dfad5a1d19be55a3e58a076a69f916; CurrentContacts blob45912f1080e1fef6680f00a638a5fa509117777d (12), S1–S3; Algebra blob5d6e73239bb2937d3225e85794f27910c7446791 (17),(18); original FullAction/Orders and original Derivative profile prescription. Neither original bare products nor altered hard-two target are equated to the standard scheme.

## Complete standard trace table, field order

Use BACK=(γ4γ2)^−1=diag(ε_+,ε_−), ε_+=[[0,−1],[1,0]], ε_−=[[0,1],[−1,0]]. The source checker LAMBDA[1] implements \bar r Λ and LAMBDA[0] implements r \barΛ, where r,\bar r are nonzero actual trace coefficients. The unparameterized field-order contact takes closed_equal/closed_mixed, not their negatives from commuting external odd parameters.

The exact independent SymPy script strict/check_actual_original_standard_all_trace_pair_contacts851.py evaluates all 64 entries each of four nontrivial projected contractions, including independent pure-trace and symmetric vector-spinor components in each mixed case. SHA256 70fccf1d172dabc5d7ad430d5f48a17e944ca29c615f44c8f0de94a2fb6f7fab (source with final newline), exact stdout adjacent, EXIT0. It reproduces the same-trace signs already independently checked and proves the following complete table of standard two-trace joint q-enclosure coefficients:
\[
\begin{aligned}
R_{q_\alpha}^{std}(\Lambda_\beta,\Lambda_\gamma)&=-\frac a{2\bar r}\epsilon^+_{\beta\gamma}\Lambda_\alpha,\\
R_{q_\alpha}^{std}(\bar\Lambda_{\dot\beta},\Lambda_\gamma)&=\frac a{\bar r}\epsilon^+_{\alpha\gamma}\bar\Lambda_{\dot\beta},\\
R_{q_\alpha}^{std}(\bar\Lambda_{\dot\beta},\bar\Lambda_{\dot\gamma})&=0,\\
R_{\bar q_{\dot\alpha}}^{std}(\bar\Lambda_{\dot\beta},\bar\Lambda_{\dot\gamma})&=-\frac a{2r}\epsilon^-_{\dot\beta\dot\gamma}\bar\Lambda_{\dot\alpha},\\
R_{\bar q_{\dot\alpha}}^{std}(\Lambda_\beta,\bar\Lambda_{\dot\gamma})&=\frac a r\epsilon^-_{\dot\alpha\dot\gamma}\Lambda_\beta,\\
R_{\bar q_{\dot\alpha}}^{std}(\Lambda_\beta,\Lambda_\gamma)&=0 .
\end{aligned}
\]
The zero lines follow the corresponding charge-forbidden CurrentContacts(12) current pair, and not a new numerical assumption. Other ordered pairs follow graded switch of the two odd inputs. Here a is the mixed translation coefficient in that normalization, a=1 in physical units. In particular each mixed contraction has exactly zero coefficient of the independent symmetric vector-spinor current. The original completed divergence contact takes the opposite sign, not the negative of this minus twice. This is a genuine evaluation of standard CurrentContacts(12), with no free approximation.

## Fixed original product conversion

At two odd input labels (U,V) the same-field same-enclosure conversion T_std=T Zhat gives exactly
\[
R_q^T(U,V)=R_q^{std}(U,V)-q Z_2(U,V)+Z_2(qU,V)-Z_2(U,qV).
\]
For (Λ,Λ) the earlier exact coefficient is κ_T=−a/(2\bar r)−z_+−z_F/2. For the mixed inputs in the displayed order use a proper Spin-equivariant pair correction if supplied by actual CurrentContacts standardization. At weight3 the mixed vector correction is
\(Z_2(\bar\Lambda_{\dot\beta},\Lambda_\gamma)=z_R R_{\gamma\dot\beta}\);
at odd weight7/2 the scalar-pair correction is
\(Z_2(\bar\Lambda_{\dot\beta},F_{\rm top})=z_{F,\bar\Lambda}\bar\Lambda_{\dot\beta}\).
The q\barΛ action is a derivative of the opposite charged bilinear. By the actual profile rule the correction for q\barΛ against one trace reduces to a derivative of a bilinear–trace correction of odd weight5/2; none exists. Thus, using qΛ=(1/2)ε^+F_top and actual Algebra(17),
\[
\begin{split}
R_{q_\alpha}^T(\bar\Lambda_{\dot\beta},\Lambda_\gamma)
&=\left(\frac a{\bar r}-\frac{z_{F,\bar\Lambda}}2\right)
  \epsilon^+_{\alpha\gamma}\bar\Lambda_{\dot\beta}
-z_R q_\alpha R_{\gamma\dot\beta}\\
&=\left(\frac a{\bar r}-\frac{z_{F,\bar\Lambda}}2+\frac{4r}3z_R\right)
 \epsilon^+_{\alpha\gamma}\bar\Lambda_{\dot\beta}
-z_R J_{\gamma\dot\beta\alpha}.
\end{split}
\]
The second line uses the current notation of Algebra(17) (not an independent gamma-traceless projection of it). Thus the actual standard zero symmetric correction cannot be imported into the original fixed scheme without this same-law pair correction. On the other equal input (barΛ,barΛ), q has derivative outputs on both inputs, again killing their pair corrections by weight, so R_q^T=−qZ_2(barΛ,barΛ); if its weight3 correction is ε^- (z'_+ φ+z'_- \barφ), this reads −z'_+ ε^- Λ in the same bilinear convention. Reflected formulas follow from actual adjoint plus order. 

These simplifications require the same chosen derivative/null representatives before and after the change; if the actual old fixed-ratio standard scheme and original growing T are not yet cross-identified, the exact Z_2 identity with actual output labels is the warranted statement. The original T is only manifestly signed-axis covariant before covariance standardization; where a Spin-equivariant local change is not supplied, retain its finite correction tensor rather than replacing by a single z_R. No numerical values of the original correction scalars are asserted. CurrentContacts S1/S2/S3 and finite reference original Contacts detectors are the actual source of these values. No score or native Lean inferred.
