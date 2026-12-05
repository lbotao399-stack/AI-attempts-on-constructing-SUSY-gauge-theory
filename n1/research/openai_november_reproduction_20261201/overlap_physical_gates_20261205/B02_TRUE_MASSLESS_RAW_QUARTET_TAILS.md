# Actual massless AP deep source tails with the original Pfaffian

Consider the canonical admitted adjoint overlap at \(\beta=4\log N\), with actual temporal antiperiodic seam, original positive Wilson/collar link measure \(d\mu_g\) after removing the common Wilson exponential, and original \(Z_0=\int p_0\,d\mu_g\). Here \(A=D^\dagger D\), \(p_0=\det(A)^{1/4}\) in the accepted positive orientation, and \(L_\epsilon=\epsilon^2 A^{-1}(A+\epsilon^2)^{-1}(D-D^\dagger)/2\) is the actual primitive opposite-chiral filtering error off the zero fibers. Let \(u,v\) be the *same* original gauge-dependent primitive rows with fieldwise bounds \(M_u,M_v\). All claims use the physical normalizer and do not replace mass, marker, coupling or gauge law.

## Exact raw spectral-tail distinction: one half-quartet versus one whole quartet

For \(p_0>0\), nonexceptional singular values \(0<\sigma<1\) have complex multiplicity divisible by four: the real-adjoint quaternionic symmetry doubles each chiral eigenspace of \(A\), and the unitary \(K[A(1-A)]^{-1/2}\), \(K=(D-D^\dagger)/2\), matches the chiral partners. List those values once per quartet as \(0<\sigma_1\le\sigma_2\le\cdots\le1\), repeating a value if its full multiplicity exceeds four; pad by ones if necessary. Then \(p_0=\prod_j\sigma_j^2\). For \(0<\eta<1\), write \(\Pi_\eta=\mathbf1_{(0,\eta^2)}(A)\), \(k_\eta=\#\{j:\sigma_j<\eta\}\), and \(\ell_j=\log(\eta/\sigma_j)\) for \(j\le k_\eta\). Put \(H_\eta=\sum_{j\le k_\eta}\ell_j\). On \(k_\eta=0\) both observables below vanish; otherwise
\[
\begin{aligned}
 p_0|\langle u,\Pi_\eta L_\epsilon v\rangle|
 &\le M_uM_v\,p_0/\sigma_1
 \le M_uM_v\,\eta^{2k_\eta-1}
      e^{-(2H_\eta-\ell_1)},\\
 p_0\|\Pi_\eta L_\epsilon v\|^2
 &\le M_v^2\,p_0/\sigma_1^2
 \le M_v^2\,\eta^{2k_\eta-2}
      e^{-2(H_\eta-\ell_1)} .
\end{aligned}
\]
Indeed the spectral norm of the inverse error on a GW quartet is \(\epsilon^2\sqrt{1-\sigma_j^2}/(\sigma_j(\sigma_j^2+\epsilon^2))\le 1/\sigma_j\); all other factors in the determinant are \(\le1\). These bounds include the numerator's actual row orientation, without assuming anything about it except its physical norm upper. In particular both raw integrands are bounded by \(M_uM_v\) or \(M_v^2\) respectively. On configurations where \(p_0=0\), the primitive raw two-row insertion is exactly zero by A09 saturation (at least four independent zero slots), and the auxiliary rooted rank-four pressure coefficient with \(\Pi_\eta\) is zero as defined in the rank-four packet. We are not assigning an inverse to a zero eigenvalue or claiming continuity of the positive squared divided insertion there.

The original pressure lemma (main overlap packet, `running_massless_pressure.md`) gives \(Z_0\ge e^{-CV}(1+\beta)^{-(9V+3)/2}\). Its selected independent Haar plaquettes also bound the **bare gauge integral itself** by \(\int d\mu_g\le e^{CV}(1+\beta)^{-(9V-9)/2}\), since \(p\le1\) was not needed for the upper once it was discarded. Thus \(Z_0^{-1}\int d\mu_g\le e^{C_0V}(1+\beta)^6\). For any \(c>0\), the signed primitive error integrated on
\[
 (2k_\eta-1)\log(1/\eta)+2H_\eta-\ell_1
 \ge (C_0+c)V+6\log(1+\beta)
\]
is at most \(M_uM_v e^{-cV}\) in absolute value. The same statement for the positive rooted error uses \((2k_\eta-2)\log(1/\eta)+2(H_\eta-\ell_1)\) and bound \(M_v^2 e^{-cV}\). These are uniform for the actual law and actual rows. In particular a single exponentially small-in-volume nonzero quartet \(\sigma_1\le e^{-C_1V}\), for sufficiently large fixed \(C_1\), has negligible signed primitive raw contribution even with **no competing gap**; the positive rooted pressure only gets this conclusion from the second tiny quartet, or comparable crowding among all other modes. At \(\eta=\beta^{-1/24}\) this also gives exponentially small raw contribution from crowding on \(k_\eta\gtrsim V/\log\beta\). It does not extend Weyl counting to the typical deeper tail.

The distinction cannot be removed by an algebraic argument from GW symmetry: in one quartet \(A=\sigma^2 I\), \(K=\sigma\sqrt{1-\sigma^2}W\) with fixed chiral unitary exchange, and unit \(v\) chiral, \(u=Wv\); all listed powers of \(\sigma\) in the limit \(\sigma\ll\epsilon\) are sharp. Other quartets can all have singular value one. This is a compatible algebra check, **not** a counterexample in the true gauge ensemble.

## Raw rooted and signed source control on all patches with many subthermal plaquettes

Choose the same fixed set \({\cal F}\) of \(3(V-1)\) independent elementary class plaquettes from the established pressure lemma. In the actual cap event that at least \(k\) faces from \({\cal F}\) have chord at most \(d\), \(0<d\le(1+\beta)^{-1/2}\), the normalized bare gauge budget is
\[
 \frac{1}{Z_0}\int_{\#\{p\in{\cal F}:\|1-U_p\|\le d\}\ge k}d\mu_g
 \le e^{C_2V}(1+\beta)^6\,\big[(\sqrt{1+\beta}\,d)^3\big]^k.
\]
For a fixed \(k\)-subset, replace the corresponding retained single Wilson integrals by their cap integrals \(\le C d^3\), leave the other \(3(V-1)-k\) Wilson integrals bounded by \(C(1+\beta)^{-3/2}\), then union bound over subsets. The factor from the binomial and single factor constants is absorbed in \(e^{C_2V}\). For \(d=\beta^{-1/2-\delta}\) with fixed \(\delta>0\), \(k\gtrsim_\delta V/\log\beta\) suffices for an exponentially small bound; for \(d=O(1/N)\), \(k\gtrsim V/\log N\) suffices. By the exact raw integrand bounds above, the same estimates apply to the physical signed error and raw positive rooted coefficient, even through arbitrarily thin spectral poles. The event that some gauge brings the field within \(O(1/N)\) of *any* flat toron is contained in the \(k=3(V-1)\) cap event, since flatness controls every actual elementary plaquette irrespective of frames. Thus this energy estimate strengthens mere tiny original vacuum probability of globally flat caps to negligible contribution in both insertion integrals. No independence of \(u,v\) from spectrum or gauge is used.

These results legitimately discard extreme logarithmic tails and highly constrained subthermal caps. They do not bound original rough-field contributions of ordinary isolated low quartets (even \(N^{-O(1)}\) is far above the bound's exponential threshold), nor a physical renormalization factor faster than the corresponding tail scale, nor the full B02 gate.
