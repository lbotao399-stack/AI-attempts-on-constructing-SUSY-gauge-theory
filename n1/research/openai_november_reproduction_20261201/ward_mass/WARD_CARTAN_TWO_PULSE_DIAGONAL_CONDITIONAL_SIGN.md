# A genuine negative diagonal slope after restricted Cartan sign integration

Use the commuting direction-one pulse family at mass \(-1/2\) with pulse centers \(0,t+1\), \(t=N/3\), and amplitudes \(\sigma\epsilon,\xi\epsilon\) with independent signs before the Pfaffian tilt. The unmarked spatial slice is the identity, with the neutral thermal inverse in the original AP convention. Average the temporal Cartan toron. Keep the original Wilson weight and original Pfaffian on this restricted family, not equal post-integration weights. The four Wilson actions agree.

The four-leaf neutral electric coefficient has lobes \(\pm e\) at each center shifted by \(\mp1\), where \(e=\sin\epsilon\), and zero at the center. Therefore at fixed signs the electric self-overlap has \(X(t)=0,\ X(t-1)=-\sigma\xi e^2/N,\ X(t+1)=2\sigma\xi e^2/N\), including temporal translation averaging. The equal-time norms do not see the sign choice. With \(f_k=a^{k-1}/(1+a^N)\), \(b_k=a^{N-k-1}/(1+a^N)\), \(a=1/2\), the [neutral spin trace](../majorana_elimination/ward_matched_flux_orbits.md) is \(c_2^E(k)=-2X(k)(b_k+f_k)\). This gives the normalized centered slope at fixed signs,
\[
 -\sigma\xi\,\frac{e^2}{N}
 \big[2(b_{t+1}+f_{t+1})+(b_{t-1}+f_{t-1})\big].
\]
Ordinary action, central-clock readout, and equal-time electric norm therefore cannot imply the slope fieldwise. With the identity spatial reference there is no magnetic baseline.

For the *integrated* result, adapt [the native charge-projection identity](../majorana_elimination/cartan_holonomy_ward.md#the-four-holonomies-and-the-charged-pfaffian) to these pulse centers. Set \(j=t,\ell=N-t-2\); let \(F\) be the common positive native unmarked slab, \(F_\pm\) the two actual pulse slabs, and \(\Pi_0\) the total Cartan-charge-zero projection from the temporal toron. The oriented vacuum sum with coefficient \(\sigma\xi\) is
\[
 \sum_{\sigma,\xi}\sigma\xi\,\operatorname{Tr}(\Pi_0 F_\sigma F^j F_\xi F^\ell)
 =\| F^{j/2}(F_+-F_-)F^{\ell/2}\Pi_0\|^2_{\rm HS}.
\]
The unsigned sign sum replaces the difference by a sum and is strictly positive. The difference is also strictly positive: the squared two-hole amplitude of \(F_+-F_-\) on the neutral top state is \(4N^3\sin^2(2\epsilon)\) by the original canonical pairing formula. Here the lower bound on the middle spatial Wilson factor is \(a=1/2>0\), so all outside slab powers are invertible. Dividing the signed by the unsigned sum gives \(\langle\sigma\xi\rangle>0\) and the centered \(c_2^E\) slope is strictly negative on the resulting toron- and pulse-sign-integrated restriction. At \(N=36,\epsilon=1/200\) the prefactor before \(\langle\sigma\xi\rangle\) is about \(1.018\,10^{-9}\) in the stated normalization.

This compares two signed readouts in an actual restricted gauge family, preserving the AP seam. It is not integration over all \(SU(2)\) links and does not pay a complement bound or determine both heavy Ward sign directions.
