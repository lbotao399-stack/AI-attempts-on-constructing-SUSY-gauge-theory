# Nonzero generated classical bond-Hessian jet on an exact smooth Cartan direction

This is a local generated noise term of the actual November classical joint action, not the inherited bare Wilson seed. Primary PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb, commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02: §7.1 (p.37), §8.7 minimizing branch, and (9.22). The original law fixes J≥4 and odd L≥3, the one-dimensional centered uniform probability on {- (L-1)/2,...,(L-1)/2}, w its J-fold convolution in four dimensions, identical translated patches at adjacent roots, and the rooted frame and weighted nearest-group bond mean. This calculation uses a literal branch germ on the lifted cover (all directions infinitesimal); not a finite flux on a periodic torus, and not an actual full delayed numerical hierarchy.

Fix distinct axes i,j, a unit imaginary quaternion e, a bond from root 0 to L e_i, and the exact fine fields
\[
 U_i(x)=\exp[e(\epsilon B x_j/L^2+\eta x_j^2/L^3)],\qquad U_k(x)=1\quad(k\ne i).
\]
Both directions are commuting and independent of x_i. Translation by L e_i identifies the entire two actual frame optimization problems, with the same relative rooted normalization. Each root frame commutes with e by uniqueness and the constant conjugating centralizer, and the translated frame equals the original frame exactly in translated coordinates. Consequently the two frames cancel in the actual bond samples, with no replacement or approximation:
\[
 X_x=\exp[e(\epsilon B x_j/L+\eta x_j^2/L^2)].
\]
This uses the actual strict minimizing branch, which holds in an open germ since the fixed patch is finite. The tags there have likelihood one. Because the fields and frames commute, no ordered-Cartan simplification is applied to a noncommuting branch.

Let Y be the one-coordinate random integer with the J-fold centered L-block probability and set Z=Y/L. The actual nearest unit quaternion mean is the phase of
\[
 \mathbb E \exp[i(\epsilon B Z+\eta Z^2)].
\]
The actual output coarse bond at eta=0, on the selected germ, is the identity: even Z distribution makes the mean real and positive near epsilon=0. Its right derivative angle in eta at eta=0 is exactly
\[
 j(\epsilon)=\frac{\mathbb E Z^2\cos(\epsilon BZ)}{\mathbb E\cos(\epsilon BZ)}
 =m_2-\frac{\epsilon^2B^2}{2}(m_4-m_2^2)+O(\epsilon^4).
\]
Here m_k=E Z^k. This is a computed second-background derivative of the actual nonlinear predictor, rather than only its flat first jet. For held coarse bond identity the original noise action is kappa times its SU2 chord cost 1−cos q in unit quaternion angular coordinates. Thus the exact one-bond fine Hessian in the eta direction is
\[
 H^{\rm noise}_{\eta\eta}(\epsilon)=\kappa\,j(\epsilon)^2
 =\kappa m_2^2-\epsilon^2 \kappa B^2 m_2(m_4-m_2^2)+O(\epsilon^4).
\]
If another Lie metric convention is used the unit angular derivative must be converted at both ends; the display uses the primary quaternion chord cost convention. This is a Taylor coefficient, not the twice-epsilon derivative (which includes a factor 2). Since the L-block probability gives positive mass to distinct values of Y², strict variance m4−m2²>0. Therefore the actual stationary joint program contains a strictly negative generated direct fine-bond Hessian contribution on this admissible smooth polynomial direction. It is not the stationary coarse Hessian, its E mirror projection, or its sign: other bond/base terms and the stationary Schur correction are uncomputed.

For centered uniform integer X of odd L,
\[
 E X^2=(L^2-1)/12,\quad E X^4=(L^2-1)(3L^2-7)/240.
\]
Independence and mean zero give
\[
 E Y^2=J EX^2,\quad E Y^4=J EX^4+3J(J-1)(EX^2)^2.
\]
In the same structural L=3,J=6 fixture used in the previously verified Wilson-seed calculation: E Y²=4, E Y⁴=44, m2=4/9, m4−m2²=28/81. The exact normalized fixture is
\[
 j(\epsilon)=4/9-(14/81)B^2\epsilon^2+O(\epsilon^4),\quad
 H_{\eta\eta}^{\rm noise}/\kappa=16/81-(112/729)B^2\epsilon^2+O(\epsilon^4).
\]
The coefficient -112/729 is strictly nonzero. It is a genuine local generated nonlinear term, not an arbitrary synthetic quartic perturbation. The checker enumerates the exact convolution of original uniform block weights and compares independently to the moment formula, with BigInt exact arithmetic. It does not claim the fixture satisfies all original scale ratio/delay constraints.

For fixed J as L→∞ the normalized moments tend m2→J/12 and m4→J/80+J(J−1)/48. Thus m4−m2²→J(5J−3)/360 and the coefficient tends −kappa B² J²(5J−3)/4320. The normalized contribution does not vanish merely because L grows: it is created at the active adjacent noise step. This is distinct from the transmitted bare seed decay and from the geometric forgetting of older remainder rows. Along varying J use the exact finite polynomial formula rather than a fixed-J limit. It provides a unit test for the exact joint classical algorithm with an actual nonzero nonlinear derivative, not a physical correction or a complete stationary numerical contraction. To determine h_E requires full finite shape source Hessian and Schur history, original actual physical normalization and paired source, including all color directions and guards.

## Independent audit
Independent 944_ward_math: narrow ACCEPT exact local germ. Adjacent translated commuting frame cancels, eta angular derivative is m2−(eps²B²/2)Var(Z²), chord Hessian κj², −112/729 at L3 J6, fixed-J limit correct. Independent checker PASS422. Direct held adjacent noise only, no Schur/coarse E or selected hierarchy coefficient.
