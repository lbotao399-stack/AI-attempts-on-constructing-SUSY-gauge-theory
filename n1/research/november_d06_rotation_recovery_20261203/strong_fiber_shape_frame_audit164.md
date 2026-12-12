# R164 independent audit: a uniform frame of actual quartic modes

D06 Issue #300 / PR #303; original Wilson–Majorana, operator Renko6626.
Native Dot shape_frame_review164, separate mathematical scope audit,
not a human review or a formal proof. Exact parent
092be37df94c2c3f7bfec78738516e8c7c595ac2. Checked current pinned copies:
R154 mask_gap154 (199289fca28db4431575d9f1cfdf02c29449ab5c), R163
one_link_jets163 (a65631730c0fe801cf40fe9d367464f24b5775e3),
fiber_quartic163 (8ebe0d793f209071d8e29fb9494772e25c84c126),
fiber_quartic_source163 (e1a14e661b5f32ca91235dec05fc3f8d2f77a37d),
R162 shared_tree_masks162 (f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0)
and relative_dense_heat157 (c20b65dc98efb3ad37268d173e7770dd4aedcece).

**Conditional Gram.** Once the actual strong held \(Y\) is fixed,
each R163 \(W_e\) depends only on its own edited coordinate, including
its fixed tangent axis and characteristic denominators. It is exactly
centered under the full conditional, not centered under a reference
product. By the R163 antipodal cutoff argument its link gradient is in
\(L^2\) with squared norm at most \(C\kappa_e\). Different coordinates'
gradients are orthogonal in the product metric. The true R154
conditional Poincare inequality therefore gives \(G\preceq C I\).

For the lower bound take real coefficients at fixed \(Y\) and choose
the smooth vector field \(Z_e=c_e\kappa_e^{-1}\chi(\theta_e)\nabla_e W_e\),
with nonnegative cutoff equal to one on a small fixed cap and zero
before the antipode. Its squared norm is \(\le C\beta^{-1}\sum_e c_e^2\),
and its squared covariant derivative Hilbert–Schmidt norm is
\(\le C\sum_e c_e^2\) pointwise, since the derivative is block diagonal
and the bounded-cap chart derivatives of \(W_e\) are respectively
\(O(\sqrt{\kappa_e})\) and \(O(\kappa_e)\). A fixed rescaled box near
\(X_1=\pi/2,\ X_\perp=0\) has uniform positive one-link probability
even given the other edited coordinates, by the exact tilted vMF
formula and bounded one-link action oscillation. R163's
\(\phi_e(t)\to e^{-t^2/2}\) at \(t=1,2\) gives uniform convergence of
\(\partial_{X_1}W_e\) on that box to
\(-2e^2\sin(2X_1)+4e^{1/2}\sin(X_1)\), nonzero at its center.
Normal-coordinate metrics are uniformly comparable there. This gives
\(\mathbb E[\chi\kappa_e^{-1}|\nabla_eW_e|^2\mid Y]\ge c>0\).

For \(\mu\) of density proportional to \(e^{-V}\) relative to volume,
\[
 \mathbb E_\mu(\operatorname{div}_\mu Z)^2
 =\mathbb E_\mu[\operatorname{tr}((\nabla Z)^2)
       +\operatorname{Ric}(Z,Z)+\operatorname{Hess}V(Z,Z)].
\]
For a direct derivation, integrate
\(-Z^i\nabla_i(\nabla_jZ^j-V_jZ^j)\), commute the contracted
covariant derivatives, then integrate in \(j\); the first derivative
terms of \(V\) cancel. The trace term is bounded above by the squared
Hilbert–Schmidt norm. Ricci is bounded in the product metric. The
full conditional potential Hessian is bounded above in operator norm by
\(C\beta\), using the diagonal Wilson part and preserved whole
R134/R163 fermion Hessian, not a sum of fixed-coordinate jet bounds.
Thus the divergence has \(\|\operatorname{div}_\mu Z\|_2^2\le C\sum c_e^2\).
Pairing \(\nabla\sum c_eW_e\) with \(Z\) gives at least \(c\sum c_e^2\);
weak integration by parts is legitimate since \(Z\) is smooth and
the witnesses are in the form domain. Cauchy yields \(G\succeq c'I\).
Complex coefficients follow by splitting into real and imaginary
parts in the real Gram matrix. No one-form-gap claim is made.

**Source price.** The actual per-fiber projection of \(q_p\) has
coefficients \(G^{-1}b\), \(b_e=\mathbb E[W_e q_p\mid Y]\). Inversion is
measurable and coefficients can be set to zero outside the strong
held event. Contraction of this projection and the lower Gram bound
imply an averaged squared coefficient bound \(C\|q_p\|_2^2\);
pointwise control of this norm is not necessary. Its correction
is orthogonal to held tests, so Cauchy after exterior/chart averaging
bounds its pairing with \(u\) by the averaged feature norm times
\((\mathbb E_{S,\gamma}\|(I-P_{S,\gamma})u\|_2^2)^{1/2}\).
R162 tower domination puts the latter below the original dense-form
square root. For actual slow tests at \(\delta=a^{4/3}\) the cost is
\(\operatorname{poly}(\beta)\sqrt\delta\); squaring at the first-band
price gives \(a^{4/3-2/5}=a^{14/15}\), times a polylogarithm.
This is a true positive-law correction within the R163 unmarked
comparison, not a bound on the remaining source, a completed joining,
or an assertion about signed conditional probabilities.

**Exact reviewed proof and cross terms.** Read the final
shape_frame164.md blob 2b83aaf4c9c23f34b628e5d5db229aafaf47a965.
The stated coefficient estimate follows since on each strong fiber
\(\|c\|^2\le c_0^{-1}\|D_\gamma\|_{2|Y}^2
 \le c_0^{-1}\|q_p-P_\gamma q_p\|_{2|Y}^2\); integrate.
The weak energy-dual bound gives slow correction norm \(O(\sqrt\delta)\)
times the true mode norm. Its cross term is priced at exponent
\(2/3-2/5=4/15\) and its square at \(4/3-2/5=14/15\).
The heat insertion uses the self-adjoint square-root heat on both
slots and energy duality, with \(\|e^{-tA_*/2}q_p\|\le\|q_p\|\) and
\(\sup_\lambda\sqrt\lambda e^{-t\lambda/2}\le C/\sqrt t\).
Thus the full-time cross and square have respective powers
\(41/60-2/5=17/60\) and \(41/30-2/5=29/30\); the \(\beta^2\) in
the heat clock and existing source bounds cost only logarithms.
If one requires the fitted correction itself to lie in the fully
gauge-invariant Hilbert space, use residual root-conjugation
averaging, a contraction commuting with the dense form; direct
pairing against physical invariant tests needs no such adjustment.

Final integration receipt: the accepted proof was then identical except renaming the scalar trial and adding the residual-root-conjugation contraction already discussed in this audit. Final proof blob c1ab6798924a1495b14b5224a65e9863b5dba4bc.
