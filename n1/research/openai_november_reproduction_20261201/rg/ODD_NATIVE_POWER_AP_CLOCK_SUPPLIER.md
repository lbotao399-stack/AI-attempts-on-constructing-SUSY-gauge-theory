# Native odd AP norm through a power of the inverse coupling

For the actual near-pole interval of [the native growing-clock supplier](ODD_NATIVE_GROWING_AP_CLOCK_SUPPLIER.md), including \(m=-.48/\beta\) and \(|m|\lesssim\beta^{-1}\), the native odd AP blade can be chosen with uniformly positive norm through \(t\le c_\alpha\beta^\alpha\), for any fixed \(0<\alpha<1/9\). For later clocks the lower bound is \(c\exp(-Ct/\beta^\alpha)\). The clock and boundary signs are the original ones.

## Relative kinetic smoothing with rare identity steps

For a spatial link set \(S\) of size \(o(\beta)\), define \(h=1/\beta\), \(\widetilde K_i=(1-h)K_i+hI\) and \(\Omega=\prod_{i\in S}\widetilde K_i^{1/2}\). Keep the spectator kinetics unchanged. The uniform local omission estimate in the growing-clock supplier holds for all subsets \(J\subset S\) with the same constant: \(\operatorname{Tr}(B K_{J^c})\le C^{|J|} Z\). Expanding the mixture and using positivity gives
\[
 \operatorname{Tr}(B\,\Omega^2K_{S^c})\le [1+h(C-1)]^{|S|} Z.
\]
Here \(B\) is the same positive AP remainder at an unmarked step. It can be extended by zero outside the Gauss space; local color-covariant factors in operator bounds may act on the unrestricted space.

On doubled spin \(n\), \(\lambda_n=I_{n+1}/I_1=\prod_{k=1}^n r_k\), \(r_k=I_{k+1}/I_k\). The Bessel identity \(r_kr_{k+1}=1-2(k+1)r_k/\beta\), with \(1\ge r_k\ge [1+2(k+1)/\beta]^{-1}\), gives \(\lambda_n\le C\exp[-c\min(n^2/\beta,n)]\) by pairing adjacent ratios. For \(|s|\le2\) and \(n+s\ge0\), the relative difference of \(\sqrt{\lambda_{n+s}}\) and \(\sqrt{\lambda_n}\) with denominator \(\sqrt{(1-h)\lambda_n+h}\) is bounded by \(C\delta\), \(\delta=\sqrt{\log\beta/\beta}\). Below \(n=A\sqrt{\beta\log\beta}\) this follows from the adjacent-ratio lower bound; above, both roots are \(O(\beta^{-2})\) for large \(A\), and the denominator is at least \(\sqrt h\). The same bound holds for the two tilted roots since \(x\mapsto\sqrt{(1-h)x^2+h}\) is 1-Lipschitz.

Each adjoint link matrix multiplier \(U_i\) or its inverse has norm one on a fixed auxiliary color space, and only shifts doubled spin by at most two. Each separate spin band has norm at most one by orthogonality. Thus
\[
 \|[K_S^{1/2},U_i]\Omega^{-1}\|+\|[\Omega,U_i]\Omega^{-1}\|\le C\delta
\]
(the spectator ratios are at most one). The normalized conjugate \(\Omega U_i\Omega^{-1}\) has norm at most \(1+C\delta\). For either commutator a word of length \(j\) therefore costs \(Cj\delta e^{Cj\delta}\), by telescoping through the conjugated suffix. No expansion into individual internal color labels is used.

## Positive walk representation and physical clock

Write \(P_R=(6I-\Delta_R)/6\) for the spatial covariant nearest-neighbor walk, \(q=6/(6+L^{-2})\). The spatial squared resolvent is
\[
 (L^{-2}+\Delta_R)^{-2}
 =(6+L^{-2})^{-2}\sum_{j\ge0}(j+1)q^j P_R^j .
\]
Each row power averages the \(6^j\) ordered adjoint words along its walks. Truncate at \(D=C L^2\log L\), so the normalized row \(c_0 L^{-5/2}\) times the truncated resolvent is uniformly within any desired inverse power of \(L\) of the exact row in operator norm, by summing the geometric tail. The exact row has norm bounded by a fixed constant from scalar heat domination. Hence with fixed small \(c_0\), each real linear Clifford row \(P_j\) has norm at most one by CAR. The sum of absolute normalized walk coefficients is \(O(L^{3/2})\). Averaging \(j\delta e^{Cj\delta}\) under the weights \((j+1)q^j\) contributes \(O(L^2\delta)\) when \(L^2\delta=o(1)\). The endpoint Clifford vector and the fixed auxiliary dimension contribute only constants, so both relative commutators of one \(P_j\) are \(O(v)\), \(v=L^{7/2}\delta\), and \(\|\Omega P_j\Omega^{-1}\|\le1+Cv\).

The odd blade is the phased antisymmetrization of the three Clifford rows. Telescope its fixed six products: the commutator costs \(O(v(1+v)^2)\), and that of its square has the same order for \(v=o(1)\). The normalized weighted Hilbert–Schmidt cost multiplies this by at most \(e^{Ch|S|/2}\), by the actual tilted trace above. With \(L=\beta^\alpha\), \(\alpha<1/9\), \(S=O(D^3)=o(\beta)\), \(v=o(L^{-1})\). The retained-gap omission proof therefore applies.

The near-pole equal-time norm bound from the exact blade persists under the uniform truncation, by normalized Schatten Hölder. The constant one-body shear bound for \(O'=F^{1/2}OF^{-1/2}\) and the same row approximation give \(\|O'-O\|=O(|m|+L^{-1})\). The growing-clock supplier's mixed AP trace has \(X'=O\) exactly for this choice, so combining the two weighted commutator estimates establishes \(C(0)-C(1)\le C/L\) with \(C(0)\ge c>0\). Reflection and AP spectral log convexity give \(C(t)\ge c e^{-Ct/L}\) and its constant size up to \(c_\alpha L\).

This is stronger than a logarithmic clock, but still not a nonvanishing lower bound at positive continuum separation \(t\asymp N\), not a tuned mass history, and not a construction milestone.
