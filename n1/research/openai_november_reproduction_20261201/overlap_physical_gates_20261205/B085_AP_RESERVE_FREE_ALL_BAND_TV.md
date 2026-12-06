# Polyakov total variation without projecting off reserve links

Let \(\mu=\bigotimes_i p_i\) be the actual conditional product reference, \(h\ge0\) the square root of a normalized physical/reference density, and \(G\) a measurable set of \(m\ge8\) genuinely good links fixed on each exterior. No restrictions are needed on distributions at the other links. Let all \(i\in G\) have Fisher information at most \(I_*\), and put \(\tau_k=\|(1-H^G_k)h\|^2\), where the ANOVA degree counts only coordinates in \(G\). For \(0\le k\le m/16\),
\[
 d_{\rm TV}((h^2\mu)_{\rm prod},\mathrm{Haar})
 \le \sqrt{\tau_k}+\frac{\tau_k}{2}
   +C(1+I_*)^{3/2}\left(4^k e^{-c\,m/(1+I_*)}+e^{-c'm}\right).
\]
Constants are independent of the number of nongood sites, the exterior, and all h. This supersedes the extra reserve-projection loss for the first conditional TV comparison; real influence supply and exterior eligibility remain open.

Proof. Set \(f=H^G_k h\) with mass \(a=\|f\|^2=1-\tau_k\), and let \(F_j\) be the operator Fourier coefficient of the pushforward of \(f^2\mu\) under the ordered product. Damp only good coordinates as in B085_AP_ANOVA_DAMPED_NONABELIAN_FOURIER.md. Shared representation factors need not commute, but each damping acts only on its own integration coordinate. The pair-vector proof gives
\[
 \|F_j\|\le a\,4^k\exp[-c\,m/(1+I_*)],\qquad j\ge1,
\]
using the one-link Fisher defect uniform over nontrivial spins. This alone cannot be summed at arbitrarily high spin.

For higher spins write \(f=\sum_{A\subseteq G, |A|\le k} f_A\) in its orthogonal ANOVA components (they can depend on *all* nongood links). In the term \(f_Af_B\,\rho(g_1\cdots g_n)\), integrate all coordinates in \(G\setminus(A\cup B)\) first. None appears in either scalar, and each gets replaced by its own matrix moment at its original position. Every integrated good factor has norm \(\le \min(1,C\sqrt{I_*}/j)\); the other matrices have norm ≤1. Thus, by Cauchy–Schwarz in \(\mu\) and over the possible supports, for \(j>C\sqrt{I_*}\),
\[
 \|F_j\|\le
 (C\sqrt{I_*}/j)^{m-2k}
 \Big(\sum_A\|f_A\|\Big)^2
 \le 2^m a (C\sqrt{I_*}/j)^{m-2k}.
\]
Set integer \(\Lambda=\lceil4 C\sqrt{I_*}\rceil+2\). Summing small-spin inversion terms costs \(O(\Lambda^3)\) from \((j+1)^2\). For \(s=m-2k\ge7m/8\ge7\), the high-spin sum of \((j+1)^2(\Lambda/j)^s\) over \(j\ge\Lambda\) is \(O(\Lambda^3)\) by integral comparison with an absolute constant; and \(2^m4^{-s}\le 2^{-3m/4}\). This yields an absolutely uniformly convergent matrix-coefficient inversion with constant term \(a\); uniqueness gives the density of the actual positive subprobability pushforward of \(f^2\mu\). The original versus subprobability normalization costs \(\|h^2-f^2\|_1/2\le\sqrt{\tau_k}\) and the constant term costs \(\tau_k/2\). At \(I_*=0\) the same formula follows directly since every nontrivial integrated good mean is zero.

This proof uses an exponential combinatorial cost only where all unoccupied good links have norm ≤1/4, rather than in the physically slow low-spin regime. Compared with reserving four links, it removes their mean influence loss entirely. Choose \(k\le m/16\) a sufficiently small fraction of \(m/(1+I_*)\); an original mixed Hellinger tail bound \(\tau_k=O(\beta^{-4})\) yields TV \(O(\beta^{-2})\) once the two exponential margins dominate the displayed polynomial prefactor. Counts and norms always use the actual conditional h, normalized separately for each marked and unmarked measure. On integrating adequate exteriors, the Hellinger penalty is governed by the square root of the true average tail. The true mass of deficient exteriors or their contribution to a specific target event must still be priced; an event-specific receiver sieve does not imply unconditional TV.

Signed marks. Let \(\nu=w\mu\) be a real signed marked law at an exterior and split \(w=w_+-w_-\). Apply the theorem to each normalized nonzero \(w_\pm\mu/Z_\pm\), with its own square-root likelihood and ANOVA tail. If the corresponding TV errors are \(e_\pm\), the total variation **norm** of \(\nu_{\rm prod}-(Z_+-Z_-)\,\mathrm{Haar}\) is at most \(2(Z_+e_+ + Z_-e_-)\); zero masses simply omit a branch. This retains all literal sign weights, but gives no lower bound on \(Z_+-Z_-\), nor a relative statement at a signed cancellation smaller than \(Z_++Z_-\). Estimates uniform only in \(|w|\mu\) do not automatically estimate the two branch tails: splitting at the actual node changes h.
