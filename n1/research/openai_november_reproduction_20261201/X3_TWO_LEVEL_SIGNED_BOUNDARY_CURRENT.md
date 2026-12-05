# Two-level coarse dual and local residual on the true native bridge

Use the genuine AP Gauss-projected half-bridge and the concrete odd curvature–gluino multiplication frame in X3_CURVATURE_GLUINO_THERMAL_TRIAL.md. Keep its exact \(c,\lambda,\mu,\omega=|c|\lambda,\sigma,k=1-\mathbb E(|c|\mid x)\) and native equal-time overlap vector \(\ell\) with total \(C=C_{VV}(0)\). The formula below constructs an explicit candidate dual current from **actual** coarse measurements and shows precisely what must be controlled at the second level. It does not claim those native measurements have been made.

## Level I: the exact cell Galerkin solve supplies an honest coarse current

Choose a finite gauge-invariant retained cell partition \(\{A_i\}\) and coarse sign frames \(\tau_i:A_i\to\{\pm1\}\) measurable in retained variables. Set \(e_i=\tau_i1_{A_i}/\sqrt{\mu(A_i)}\) with positive cell masses. The native signed contraction \(\mathsf B\) is the physical midpoint bilinear \(\langle a,\mathsf Bb\rangle=\int a(x)c(x,y)b(y)d\lambda\); it is a positive self-adjoint contraction in \(L^2(\mu)\), not a Markov kernel. Define
\[
 G_{ij}=\langle e_i,(I-\mathsf B)e_j\rangle,\qquad
 L_i=\langle e_i,\ell\rangle,\qquad D=I-\mathsf B .
\]
If \(L\) has a nonzero component along \(\ker G\), the corresponding coarse direction has exactly zero cost and immediately passes the native trial. Otherwise set \(a=G^+L\), \(b_0=\sum a_i e_i\), \(s_0=L^\top G^+L\) and \(r=\ell-Db_0\). Then \(r\) is orthogonal to every signed cell mean and \(\langle b_0,Db_0\rangle=\langle b_0,\ell\rangle=s_0\). The explicit signed coarse dual is
\[
 J_0(x,y)=b_0(x)-\sigma(x,y)b_0(y),\qquad u_0(x)=b_0(x).
\]
It has exactly \(\operatorname{div}_\sigma J_0+ku_0=Db_0\) and energy \(s_0\), using the *same* signed bridge and killing as the physical current. Thus \(s_0\) is a primal lower bound to the native susceptibility \(\mathscr S\) and can itself give the sharp native trial if uniformly \(>C\). In the two-cell case the only coarse input is the two masses, two actual overlap averages, and the three signed edge Gram entries (including each cell's diagonal killing). No bare Wilson normalization may fill these entries.

## Level II: exact residual currents that cannot leak to coarse means

There are two explicit rigorous ways to lift \(r\).

1. **True killing.** Take \(J_r=0,\ u_r=r/k\), with the condition that \(r=0\) almost everywhere on \(k=0\) and the cost \(R_k=\int r^2/k\,d\mu\) finite. This is an honest same-bridge correction. It uses the actual projected residual, not simply \(u=\ell/k\) on all cells.
2. **Balanced within-cell gauge currents.** Keep only native within-cell edges obeying \(\sigma(x,y)=\tau_i(x)\tau_i(y)\). No discarded adverse or intercell edge is counted as killing. The retained signed gradient annihilates \(e_i\), so this subflow has identically zero coarse leakage. Suppose on \(A_i\) the retained balanced edge measure \(\omega_i\) dominates \(\omega_i^0=\gamma_i\,\mu|_{A_i}\otimes\mu|_{A_i}/\mu(A_i)\) for a verified \(\gamma_i>0\). With \(\tilde r_i=\tau_i r\) mean zero there, the concrete flow
\[
 J_{r,i}(x,y)=\tau_i(x)\,\frac{\tilde r_i(x)-\tilde r_i(y)}{\gamma_i}
                         \frac{d\omega_i^0}{d\omega_i}(x,y)
\]
on retained edges and zero elsewhere has the exact signed orientation \(J(y,x)=-\sigma(x,y)J(x,y)\), the exact divergence \(r\,1_{A_i}\), and energy at most \(R_{g,i}=\|r\,1_{A_i}\|_\mu^2/\gamma_i\). The density bound gives this energy via the same cell conditional variance identity, not a factor-counting approximation. A verified true cell Poincare gap \(\gamma_i\) on the balanced edges also suffices without Doeblin, by taking the cell Poisson gradient (weak in the actual measure). If positivity/sign balance cannot be certified, this option is unavailable, not substituted by a gauge-only heatbath.

The coarse and residual flows are orthogonal in actual energy: for every exact residual correction,
\[
 \tfrac12\int J_0J_r\,d\omega+\int k u_0u_r\,d\mu
   =\langle b_0,r\rangle=0 .
\]
Thus one obtains the **two-level bracket**
\[
 s_0\le\mathscr S\le s_0+
   \sum_i\!\inf_{\theta_i\in[0,1]}
   \left(\theta_i^2\int_{A_i}\frac{r^2}{k}\,d\mu
          +(1-\theta_i)^2\frac{\|r1_{A_i}\|_\mu^2}{\gamma_i}\right) .
\]
This combines a fraction \(\theta_i\) of each cell's residual through true killing and the rest through balanced gauge edges; their costs add in distinct components. The infimum is the harmonic combination of the two costs when both are finite, and uses the other one alone if only one is available. If both are infinite it says nothing. For a native obstruction, upper \(\le(1+\delta)C\) precludes a sharp scalar trial certifying physical fraction \(>\delta/(1+\delta)\). Conversely use \(b_0\) or a finite polynomial trial on the original midpoint family for a *uniform* positive margin; a narrow bracket around \(C\) is no positive result. All energies and overlaps share the original \(N^3 Z_N\) scale.

## Narrow the actual measurement: second native midpoint block and curvature-sector loss

Let \(P\) be the signed cell projection. The residual is precisely
\[
 r=(I-P)\ell+(I-P)\mathsf B b_0 .
\]
Its norm and per-cell energy can be bounded with either actual measured residual covariance or an explicit conservative coarse-only margin. Since \(\|\ell\|^2\le C\) and \(0\preceq\mathsf B\preceq I\),
\[
 \|r\|\le
   \sqrt{C-\|L\|^2}+\sqrt{a^\top(G-G^2)a}.
\]
Indeed the first term is the hidden equal-time overlap norm; the second is from \(\|\mathsf B b_0\|^2\le\langle b_0,\mathsf B b_0\rangle\) and \(P\mathsf B P=I-G\). Measuring the genuine second midpoint block \(H_{ij}=\langle e_i,\mathsf B^2 e_j\rangle\) sharpens that second squared term to exactly \(a^\top[H-(I-G)^2]a\). This \(H\) is a composition of the **native curvature-frame midpoint response on the same normalized physical boundary space**, not the square of its cell compression and not the pure-gauge transition at two steps. It only needs the actual conditional action of \(\mathsf B\) on the two cell functions in the two-cell test; one can use weak conditional interval estimates instead of storing a full boundary kernel.

Where direct killing is usable, the actual curvature singular-occupation inequality of the sibling note gives a *necessary global frame mismatch diagnostic*, but cannot replace a **pointwise conditional lower** on \(k(x)=1-\mathbb E_\lambda[|c(x,Y)|\mid x]\). A difference of first moments of parity pressure, or even a good balanced gauge spectral gap on angular cells, says nothing about this local source-killing weight. Conversely a large \(k\) makes it easy to construct an obstruction flow for the native source, not a proof of positive current. Both terms are physically distinct and retained above. This supplies an explicit test with coarse native \(G,L\), one genuine second response covariance \(H\), and a verified local sink or balanced-edge capacity bound; the actual interacting values still need independent evaluation.


### Retained compression and extra killing from hidden sign cancellations

One may run the whole construction on true retained variables \(z=z(x)\), not the full large boundary coordinates. Use the actual pushed-forward symmetric bridge \(\lambda_z\) and first average the **signed** response \(c_z(z,z')=\mathbb E_\lambda[c(X,Y)\mid z(X)=z,z(Y)=z']\). Then \(\omega_z=|c_z|\lambda_z,\sigma_z=\mathrm{sgn}(c_z),k_z(z)=1-\mathbb E_{\lambda_z}(|c_z|\mid z)\) give exactly the original physical quadratic form restricted to scalar retained amplitudes. This is not the pushforward of \(|c|\lambda\) with signs erased. In fact
\[
 k_z(z)=\mathbb E_\mu[k(X)\mid z]
        +\mathbb E_\lambda\!\left[\mathbb E_\lambda(|c|\mid z,z')-|c_z(z,z')|
                                   \ \middle|\ z\right].
\]
The second term is a nonnegative **coarse cancellation loss** in addition to native fermionic loss; throwing it away by taking absolute values first would spuriously improve the cell graph. The native \(\ell\) must likewise be conditionally compressed with the actual \(\mu\). These conventions make the coarse divergence identity exact in the retained scalar test space. Refining the retained sigma algebra increases the best susceptibility variationally, but cannot be assumed to preserve any particular gauge-only conductance or source occupation.
