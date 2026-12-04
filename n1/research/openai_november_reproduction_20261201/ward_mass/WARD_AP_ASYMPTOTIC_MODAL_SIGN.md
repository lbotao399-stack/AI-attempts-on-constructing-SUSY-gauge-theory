# Heavy Ward modal sign obstruction on every sufficiently large even admissible AP cutoff

This extends WARD_N36_INFINITESIMAL_MODAL_SIGN_OBSTRUCTION.md within the actual **restricted profiles**. Take \(N=6k\), \(t=N/3\), \(m=-1/2\), original temporal AP fermions, periodic spatial fields, and the one direction-one Cartan bond \(U_1(\tau)=\exp(\epsilon \cos(2\pi j\tau/N)n)\), with all other links flat. Keep the three original stencil clocks \(t-1,t,t+1\), both spatial sums, all temporal origins, and full E/B clover contractions. Compare \(j=1\) to \(j=N/2-1\). For every sufficiently large \(N=6k\) their leading \(\epsilon^4\) Ward numerator coefficients are negative and positive, respectively, and both matching determinant coefficients are strictly positive. This does not give an explicit all-cutoff threshold or an unrestricted sign.

## Exact actual AP pole formula

For each periodic spatial momentum set \(u_i=1-\cos p_i\), \(W=\sum u_i\), \(A=1/2+W\), \(s_p=\sum\sin^2p_i\), \(D=A^2+1+s_p\) and \(\cosh\kappa=D/(2A)\). The full Wilson denominator at antiperiodic frequencies is \(D-2A\cos p_0\). In particular for \(0\le h\le N\) its exact Fourier coefficient is
\[
 F_h(\mathbf p)=\frac{q^h-q^{N-h}}{\sqrt{D^2-4A^2}(1+q^N)},\qquad q=e^{-\kappa}=\frac{2A}{D+\sqrt{D^2-4A^2}} .
\]
It is the difference of both genuine AP images, not a replacement by an infinite cylinder. Derive it by periodizing the infinite sequence \(q^{|h|}/\sqrt{D^2-4A^2}\) with alternating signs. The \(m+W_{\rm full}\) and temporal-spin sine numerators are \(A F_h-(F_{h-1}+F_{h+1})/2\) and \((F_{h-1}-F_{h+1})/2\), respectively. Thus all signed split-spin contractions of the parent script can be computed by the same true spatial momenta and exact \(F_h\), reducing \(O(N^4)\) work to \(O(N^3\log N)\) with binary powers.

For reference let \(A_E,B_E\) be the two weighted numerator sums, using spatial weight \(x_w=\sum_i2(1+\cos p_i)\), and let \(A_B,B_B,I_B\) be the two sums plus \(F_h\) itself with weight \(y_w=\sum_i2(1+\cos p_i)(s_p-\sin^2p_i)\). All five sums have spatial prefactor \(1/(3N^3)\). The corresponding Clifford factors for \((EE,EB,BE,BB)\) in spin \(\sigma\) are \(((A_E-\sigma B_E)/8,-\sigma I_B/4,\sigma I_B/4,(A_B+\sigma B_B)/2)\). The four origin-averaged leading profile factors are \((2z^2\cos h\theta,-z\sin h\theta,z\sin h\theta,\cos h\theta/2)\), with \(z=\sin\theta,\ \theta=2\pi j/N\). Keep their opposite cross signs. Let \(\mathscr D f=(f(t+1)-f(t-1))/2\). In this notation the leading electric and magnetic slope vectors are
\[
 T=\Big[\frac{z^2}{2}\mathscr D(A_E\cos h\theta),-\frac{z^2}{2}\mathscr D(B_E\cos h\theta)+\frac z2\mathscr D(I_B\sin h\theta)\Big],
\quad
 B=\Big[\frac12\mathscr D(A_B\cos h\theta),\frac12\mathscr D(B_B\cos h\theta)+\frac z2\mathscr D(I_B\sin h\theta)\Big].
\]
The original signed numerator is \(\det(T,B-T)=\det(T,B)\). The matching determinant is \(\det(C,T)\), where \(C\) is the full center-current vector with spin difference first, spin sum second. Every quantity here is before the common \(N^{-3}\) each row. There is no coincident/contact substitution or continuum limit within the exact formulas.

## Controlled large-\(N\) sign mechanism

The global dispersion minimum is nondegenerate and unique: \(D-(5/2)A=W/2+2\sum_{i<j}u_i u_j\ge0\), with equality only at \(\mathbf p=0\). Near it, \(\kappa=\log2+|\mathbf p|^2/3+O(|\mathbf p|^4)\). For \(K_N=N^{-3}\sum_{\mathbf p}F_t(\mathbf p)\),
\[
 K_N\sim\frac43\left(\frac3{4\pi t}\right)^{3/2}2^{-t}.
\]
Indeed the second AP image is smaller relative to the first by at most \(2^{-(N-2h)}\) at each of these clocks, and \(1+q^N\) changes the first by at most \(2^{-N}\). Away from the unique minimum the summands are exponentially subleading. On rescaling \(\mathbf p\to\sqrt t\,\mathbf p\), the mesh step is \(2\pi\sqrt t/N\to0\), and the quadratic lower bound on \(\kappa-\log2\) in a compact neighborhood gives Gaussian domination for Riemann sums including every fixed polynomial weight. Thus \(\langle|\mathbf p|^2\rangle\sim9/(2t)\); this argument does not replace a small discrete spectrum by a fixed number of spatial modes.

Consequently at \(h=t+d,\ d\in\{-1,0,+1\}\), multiplying the following leading terms by \(2^{-d}\) gives the leading kernel values there:
\[
 (A_E,B_E)=(-3,3)K_N+o(K_N),\qquad
 (A_B,B_B,I_B)=(-9,9,12)K_N/t+o(K_N/t).
\]
Here \(A-\cosh\kappa=-3/4+O(|\mathbf p|^2)\), \(\sinh\kappa=3/4+O(|\mathbf p|^2)\), \(x_w/3=4+O(|\mathbf p|^2)\), \(y_w/3=(8/3)|\mathbf p|^2+O(|\mathbf p|^4)\). The mixed kernel survives at the order needed because the modal sine itself is \(O(t^{-1})\).

Write \(\alpha=+1\) for \(j=1\) and \(-1\) for \(j=N/2-1\), \(c=2\pi/3,\ s=\sqrt3/2\). Then \(tz\to c\); at the central even clock \(\cos(t\theta)=-1/2,\ \sin(t\theta)=\alpha s\), while the neighboring trigonometric factors pick up \(\alpha\) relative to these limits. The weighted centered coefficients of cosine and sine thus tend to \(3\alpha/8\) and \(-3s/4\), respectively. Define
\[
 a=\frac{9c^2}{16},\quad b=\frac{9cs}{2},\quad j_0=\frac{27}{16}.
\]
The native vectors tend, in their indicated units, to
\[
 \frac{t^2 T}{K_N}\to(-\alpha a,-\alpha a-b),\qquad
 \frac{t B}{K_N}\to(-\alpha j_0,\alpha j_0),\qquad
 \frac{t C}{K_N}\to(-9/4,9/4).
\]
The full signed limits of the two \(\epsilon^4\) coefficients are therefore
\[
 \frac{t^3}{K_N^2}P_\alpha^{(4)}\longrightarrow -j_0(2a+\alpha b),\qquad
 \frac{t^3}{K_N^2}\widehat\delta_\alpha^{(4)}\longrightarrow
 \tfrac94\alpha(2a+\alpha b).
\]
Since \(b/2a=4s/c>1\), this proves opposite \(P\) signs and both positive orientations for all sufficiently large even admissible cutoffs. The limit is with \(m=-1/2\) in every original AP integer-cutoff operator. These are exponentially attenuated restricted sources, not a continuum current-normalization claim. In particular observing the vast majority of pure modes individually negative at one cutoff is not the relevant unrestricted criterion.

The neutral color inverse is exactly flat for these full Cartan clovers. In the oriented sea, for each \(N\) positivity holds on a sufficiently small real angle interval by continuity at the invertible flat operator. Hence the strict leading signs are realized by actual small nonzero angles. Both profiles are time reflection invariant. The common Wilson action is matched exactly by adjusting the two small amplitudes, because each action is \(N(1+\sin^2(\pi j/N))\epsilon^2+O(\epsilon^4)\) with positive derivative near zero. Thus the previously finite equal-action pointwise obstruction persists along an unbounded sequence (indeed every sufficiently large \(N=6k\)) at arbitrarily small curvature. No measure concentration claim, determinant lower bound after unrestricted ensemble integration, or score change follows.

## Directed finite replays

The companion integer-interval checker reproduces the original full AP N36 signs independently by the pole sum and verifies N48, N72, N96, N120, and N144. Example coefficients before \(N^{-6}\) are:

| \(N\) | \(P_{+}^{(4)}\) | \(P_{-}^{(4)}\) | \(\widehat\delta_{+}^{(4)}\) | \(\widehat\delta_{-}^{(4)}\) |
|---:|---:|---:|---:|---:|
| 48 | \(-1.02333675037\,10^{-17}\) | \(+4.49180840091\,10^{-18}\) | \(+2.06167655912\,10^{-17}\) | \(+4.27177338757\,10^{-17}\) |
| 72 | \(-1.70635628913\,10^{-23}\) | \(+7.35129332479\,10^{-24}\) | \(+2.62835109378\,10^{-23}\) | \(+3.31647875214\,10^{-23}\) |
| 96 | \(-4.43935827498\,10^{-29}\) | \(+1.79869744292\,10^{-29}\) | \(+6.18537018197\,10^{-29}\) | \(+5.78633775254\,10^{-29}\) |
| 120 | \(-1.65112082017\,10^{-34}\) | \(+6.28897053347\,10^{-35}\) | \(+2.21329337235\,10^{-34}\) | \(+1.68027093546\,10^{-34}\) |
| 144 | \(-7.92363709\,10^{-40}\) | \(+2.86306345\,10^{-40}\) | \(+1.046719588\,10^{-39}\) | \(+6.82292593\,10^{-40}\) |

These finite checks do not prove absence of gaps between sampled periods and the unspecified sufficiently-large threshold. The geometric and Gaussian proof supplies the eventual statement.
