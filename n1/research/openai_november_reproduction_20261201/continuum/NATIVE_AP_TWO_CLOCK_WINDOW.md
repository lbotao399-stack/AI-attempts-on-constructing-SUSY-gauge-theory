# A two-clock bridge to the physical AP gap window

For the even local singlet in [massless hopping spectrum](../majorana_elimination/massless_hopping_spectrum.md),
let \(F_N(R)=\int e^{-(R-2)h}\,d\nu_N(h)\), where
\(\nu_N\) is its positive lag-two measure. Its original two-image
observable is \(H_N(R)=F_N(R)+F_N(N-R)\) at disjoint lags.
For a reflected odd mark with a fixed slab, the same argument
holds after a fixed shift of the starting lag and its actual
opposite-parity spectral measure. It does not identify the
even and odd measures, or the transported charged force (which
has a different source and intermediate sector).

For \(2\le S<R\le N/2\) one has the exact inequality
\[
 \nu_N([0,\eta])\ge \tfrac12 H_N(R)
                          -e^{-(R-S)\eta}H_N(S).
\]
The reverse image is at most the forward at \(R\); the
forward high-gap part is at most \(e^{-(R-S)\eta}F_N(S)\).
Both uses of the second image preserve the original positivity.
So \(R=\lfloor N/\log N\rfloor\), \(S=\lfloor R/2\rfloor\),
\(H_N(R)\ge c R^{-k}\), \(H_N(S)\le C R^{-k}\)
would give a polynomial native spectral lower in
\([0,\log(4C/c)/(R-S)]\) and hence a polynomial physical-clock
diagonal using the actual forward image. Here \(k=10\) for
the even local singlet leading microscopic power and \(k=11\)
for the surviving odd Ward force. These two growing-lag
estimates are sufficient, not established by the donor.

For a precise failure of fixed-lag inputs, take the positive
micro-limit density \(c h^{k-1}\,dh\) on \([0,1]\), truncate
it below \(\alpha_N=\log^2 N/N\), and replace each subinterval
of mesh at most \(N^{-2}\) by its mass at its right endpoint.
The actual positive finite-dimensional AP trace can use
one vacuum state with transfer eigenvalue one and one state
with eigenvalue \(e^{-h_j}\) for each retained atom \(w_j\).
Give its probe the Hermitian vacuum-to-\(j\) and \(j\)-to-vacuum
matrix elements \(\sqrt{w_j Z_N e^{h_j}}\), and no others,
in the original form with powers \(T^{R-1}\) and \(T^{N-R-1}\).
The corresponding spectral measure at lag two is exactly
the grid measure. All these probe norms are bounded, since
\(Z_N\le1+O(N^2 e^{-N\alpha_N})\). Assign the excited states
even parity for an even mark or odd parity for an odd mark;
the corresponding trace with its stated parity assignment
is positive on the disjoint reflected diagonal. The physical
Wilson Gauss space is not being replaced by this comparison.

All fixed-lag limits agree with the limiting Laplace readings
up to \(O(\alpha_N^k+N^{-2})\), including both original AP
images. The limiting edge power is \(R^{-k}\). Nevertheless
all \(O(\log N/N)\) spectral windows are empty eventually,
and \(H_N(N/3)\le C e^{-c\log^2N}\). A small range
\([\alpha_N,2\alpha_N]\) has polynomial-in-\(\alpha_N\) mass
and gives a lower of the same subexponential type. Thus
\(\log H_N(N/3)/N\to0\) and positive log convexity, even
together with those highly accurate fixed-lag estimates,
do not imply a polynomial physical-clock lower or the
needed moving-band measure. This is a finite transfer
obstruction to the inference, not to the actual interacting
even or odd witnesses.
