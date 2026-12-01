# Single-Majorana compensation and a same-history QCD-style finite shooting step

This is an exact conditional finite-stage theorem on the existing \(SU(2)\), one adjoint Wilson–Majorana RC, not a new regulator or a score increment. The massive-QCD precedent is the explicit common shooting law plus a trace-neutral six-flavor split in the November source. A single physical gluino has no such mass ray. One can, however, compensate its **vacuum scalar** without adding a species, while retaining the actual connected response of the supercurrent and stiffness. The temperature, all sources, signed Pfaffian, and separate histories below are the original ones.

## 1. Exact one-species compensation through the actual blocking chain

At fixed finite regulator \(N,\beta,m\), let \(\mathcal R=e^{-\beta S_g}\,\mathrm{Gauss}_{CD_W(m)}\) be the original unintegrated Haar/Majorana law and \(\mathcal Z=\int\mathcal R>0\) its signed integrated partition. For a fixed \(\mathcal Z_*>0\) set
\[
 \mathcal R^{\,\natural}_{\beta,m}
   =\frac{\mathcal Z_*}{\mathcal Z_{\beta,m}}\mathcal R_{\beta,m}.
\]
The same factor must multiply the original marked densities, not individual projected components independently. This is an exact positive global scalar, not \(|\mathrm{Pf}|\), not a local determinant divided out, and not a redefinition of the bare mass. The finite derivative identities at the input are exactly
\[
 \partial_m \mathcal R^{\,\natural}
   =-\left(\Sigma-\frac{\widehat\Sigma}{\mathcal Z}\right)\mathcal R^{\,\natural},
 \qquad
 \partial_\beta \mathcal R^{\,\natural}
   =-\left(S_g-\frac{\widehat S_g}{\mathcal Z}\right)\mathcal R^{\,\natural}.
\]
Here \(\Sigma=\sum_x\lambda_x^TC\lambda_x/2\) and the Wilson stencil itself is independent of \(\beta\). For a complete marked row there is additionally its literal operator derivative, including any contact; the original hatted mass derivative is the grouped four-deletion polynomial. The positive scalar cancellation thus pays exactly the otherwise nonzero *uniform vacuum normalization direction*. It does not make the normalized law even in \(m\), nor does it set any connected response to zero.

For every exact finite sequence of linear RG maps \(B_j\) at fixed parameters, \((B_{j}\cdots B_1)(r\mathcal R)=r (B_j\cdots B_1)\mathcal R\) at the same \(r=\mathcal Z_*/\mathcal Z\). Therefore the common scalar travels through all retained unmarked and marked densities unchanged (also if the maps depend on the parameters, with that dependence retained in derivatives). Ratios of marked to unmarked densities and calibrated local jets do not change. A field Hessian of minus the log of the blocked scalar body also does not change: the extra scalar term is independent of the field on that step. Every projected hatted source row is multiplied by the same \(r\); \(P,\widehat W,\widehat\delta\) by \(r^2\), with each originally independent history still independent. In particular the compensation leaves both original physical fits and their derivatives invariant. It is not a bound on later conditional body positivity or a substitute for any connected pressure estimate. At the microscopic body the exact gauge stiffness depends on \(\beta\) and not on \(m\), but the blocked stiffness need not have this property.

## 2. Same actual current and supercurrent fits

Let \(c,\tau,d=(D_0^c c_2,D_0^c c_1)\), and \(b\) denote the original **hatted** complete source rows, including the Ward defect \(B_0\) and all \(g^2\)-weighted and contact terms. Keep the exact \(s=d-2\tau\), \(2\tau=d+mc+b\). Define
\[
 P=\det(\tau,d),\quad \widehat W=\det(c,d)>0,\quad
 \widehat\delta=\det(c,\tau),\quad F=\frac{2P}{\widehat W},\quad T=\frac{2\widehat\delta}{\widehat W}.
\]
No sign is assumed for \(\widehat\delta\). The exact coordinates of \(b\) give
\[
 F=m+\frac{\det(b,d)}{\widehat W},\qquad
 T=1+\frac{\det(c,b)}{\widehat W}.
\]
Provided \(T\ne0\), solving the complete two-component fit \(s+\mathfrak m c+A\tau=0\) gives the original mass and the mixing coefficient with this sign convention:
\[
 \mathfrak m=F/T,\qquad A=2-\frac{2}{T}.
\]
The finite-stage mass tuner below enforces \(F=0\); at that *same mass* an independent bound on \(T\) ensures regular determination of the mixing coefficient. It does not specify the mixing coefficient separately using the one mass parameter. With an independently calibrated common \(Z_S\), the separated supercurrent row \(Z_S(s+A\tau)\) vanishes there; this does not prove its local contact action.

## 3. Quantitative finite shooting on one regulator history

Let \(G(\beta,m)=\mathcal K(\beta,m)-\mathcal K_*\) for a **specified actual** differentiable stiffness/readout on the same exact blocked history with its prescribed gauge monitor. Do not substitute an auxiliary Gaussian charged path. Work in the rectangle \(|m-m_0|\le r,\ |\beta-\beta_0|\le s\) inside the actual domains. Assume positive physical \(\mathcal Z,\widehat W\) and
\[
 \partial_\beta G\ge a>0,\quad |\partial_m G|\le b_g,\qquad
 \partial_mF\ge d_0>0,\quad |\partial_\beta F|\le c_g .
\]
All derivatives include the *actual complete response*, not the explicit \(m\) term alone. Let \(|G(\beta_0,m_0)|\le E_\kappa\), \(|F(\beta_0,m_0)|\le E_F\). Require
\[
 a s>E_\kappa+b_g r,\qquad
 \mu=d_0-b_g c_g/a>0,\qquad
 \mu r>E_F+c_g E_\kappa/a .
\]
The first inequality gives opposite \(G\) signs at the two \(\beta\) faces for each \(m\). There is a unique actual implicit section \(\beta(m)\) on the rectangle. It obeys \(|\beta'(m)|\le b_g/a\), and \(|\beta(m_0)-\beta_0|\le E_\kappa/a\). On that section, the mass derivative is the exact gauge-constrained Schur slope
\[
 \frac{d}{dm}F(\beta(m),m)
     =F_m-F_\beta\,G_m/G_\beta\ \ge\mu.
\]
The final margin gives opposite \(F\) signs at the two \(m\) faces on the section and a unique common root, at distance at most \((E_F+c_g E_\kappa/a)/\mu\) from \(m_0\). It suffices to check \(|T|\ge\eta>0\) on the intersection of the section and this smaller possible-root tube (or directly at the found root). Then the original mass fit is zero and the original mixing determinant and supercurrent fit remain regular. Finite bisection with certified enclosures uses both positive margins; an accepted residual can be made as small as desired when the source determinant is regular near the root.

This theorem does **not** authorize changing the B08 prescription \(\beta_N=4\log N\). For that exact required law take the fixed section \(\beta=\beta_N\) and read \(F_m\), without a stiffness compensation unless the stiffness gate is separately proven there. The variable-\(\beta\) theorem applies to an RG stage where a physical stiffness target chooses the actual bare \(\beta\); to combine it with B08 needs a separate verified identification on the same history. A stiffness tolerance band may allow a smaller section than exact equality; a generic normalized-pressure Hessian is not automatically the prescribed stiffness. The theorem also does not equate the initial cutoff coordinate to a physically matched UV slope.

### Actual finite Wilson test of the remaining mixed response

The scalar compensation does not erase even the mixed gauge/mass derivative of the original fixed-history Pfaffian. On the \(2^4\) torus with the original AP-time and periodic-spatial stencil, choose spatial links identity and a constant Cartan temporal toron. Let \(\theta\) be its adjoint charged-link angle (the two charged colors shift \(k_0\mapsto k_0\pm\theta\), the neutral one does not). At \(k_0=\pm\pi/2\), and spatial corner with \(j\) entries \(\pi\), set \(a_j=m+2j+1\). The four-spinor determinant on each charged color is the square of \(a_j^2+1-2a_j\cos(k_0\pm\theta)\); the Pfaffian is its correctly oriented half-determinant combining all colors and both thermal modes. The two temporal modes therefore give a contribution \(\log[(1+a_j^2)^2-4a_j^2\sin^2\theta]\) per charged color, so
\[
 \partial_m\partial_\theta^2 \log p\big|_{\theta=0,m=0}
 =32\sum_{j=0}^3\binom3j
     \frac{(2j+1)((2j+1)^2-1)}{[1+(2j+1)^2]^3}
 = \frac{104544768}{34328125}>0 .
\]
The sign is fixed on this nonsingular reference by the actual free orientation; a multiplicative \(\mathcal Z_*/\mathcal Z(m,\beta)\) cannot change a \(\theta\)-derivative. This is an exact physical finite-history toron response, not the prescribed interacting transverse RG monitor, not a same-mass \(\partial_\beta F\) estimate, and not the physical \(N\ge36\) Haar integral. It discriminates the claim that vacuum centering forces all blocked matter/gauge cross response to vanish.

### Genuine fixed-stage stiffness-axis supplier for a finite-difference monitor

At the unblocked regulator, the literal sinusoidal body Hessian has \(G_\beta=[\sin(\pi/N)/(\pi/N)]^2>0\) and \(G_m=0\) in the appropriate normalized color convention. This only supplies the input gauge monitor. There is also a nonzero **first blocked gauge derivative** for a specified finite-difference monitor. Fix one actual finite-volume October outer block (#253 with the normalized #157 body \(W_m>0\)), tied noise \(\lambda\beta\), and choose a fixed nonflat coarse probe \(V\). Let
\[
 {\cal B}_{\beta,m}(V)=\int w_m(U)\exp[-\beta E_V(U,t)]\,d\mu(U,t),\qquad
 \kappa_V(\beta,m)=-\log {\cal B}_{\beta,m}(V)/{\cal B}_{\beta,m}(1).
\]
Here \(E_V=S_g(U)+\lambda\sum_e\mathrm{price}(V_e Q_e(U,t)^{-1})\) is the full original exact Wilson+tagged-noise cost in the physical conditional body, \(w_m=W_m\) (common gauge-independent normalizations cancel), and \(\mu\) includes the original body Haar and its normalized predictor tags, with their dependence on \(U\) retained. The tag law at fixed \(U\) is independent of \(\beta,m\) in this tied scalar monitor; no analytical continuation of rough tags is needed. This is not the Berezin-integrated signed partition used for the Ward numerator; it is the compatible designated **gauge** coordinate on that same coarse carrier.

Let \(e_V\) be the essential infimum of \(E_V\) in this exact measure. Then \(e_1=0\) from the open original good branch near unit fine links. If a sequence of fields and tags made \(E_V\to0\), compactness implies a flat fine subsequential limit, because its Wilson action tends to zero. Near such a limit the original tags coincide on the minimum branch with flat coarse parallel transport: paths agree up to the actual global flat holonomies, the finite minimizing frame is unique in the anchored patch, and continuous dependence forces every converging prediction to be the coarse restriction of that flat connection. This is the same flat-tag argument in the literal finite block proof. Hence zero mismatch would force \(V\) flat, contradicting the choice. So \(e_V>0\), with a constant asserted here only at the pinned finite volume and probe.

On the fixed cap compactness and the actual positive conditional body give \(0<w_-\le w_m\le w_+\) and finite \(M=\sup|\partial_m\log w_m|\). For any \(\varepsilon>0\), the region \(A_\varepsilon=\{E_V<e_V+\varepsilon/2\}\) has positive \(\mu\)-measure by the definition of essential infimum. Under the exact normalized positive conditional body, the contribution of \(E_V\ge e_V+\varepsilon\) has probability bounded by \(w_+/(w_-\mu(A_\varepsilon))\,e^{-\beta\varepsilon/2}\), uniformly in the mass cap. Thus the respective exact expected energies converge to their essential minima. Differentiating the actual logs then yields
\[
 G_\beta=\partial_\beta\kappa_V
 =\langle E_V\rangle_{V}-\langle E_1\rangle_1
 \ \longrightarrow\ e_V>0,\qquad
 |G_m|=|\langle\partial_m\log w_m\rangle_{1}
           -\langle\partial_m\log w_m\rangle_{V}|\le2M .
\]
These are actual finite-stage gauge margins for this fixed-probe monitor (eventually \(a=e_V/2\) is admissible), not true for a flat toron as a general monotonicity claim. They neither supply a Hessian in the QCD target's shrinking profile, nor yield the required Ward derivatives, nor control how the finite-stage constants scale in an admissible growing-depth calendar. The signed Pfaffian in every Ward row stays unchanged. Finite-block inputs are independently pinned in the repo's weak_coupling_actual_shell.md and reset_analytic_recentered_pressure.md; the latter also gives nontrivial conditional body derivatives at its actual small probe with controlled real-analytic comparison.

## 4. What transfers and the quantitative tasks still missing

- **Already exact:** microscopic positive signed integrated thermal normalization in the admitted cap; exact common Berezin/Haar scaling and normalized source ratios; exact original mass Ward projection and two-source fit; finite grouped/cofactor evaluation of the \(m\) derivative and centered scalar-trace identities on unmarked slices; cutoff body stiffness insensitive to \(m\).
- **Useful finite input:** derivatives of actual *conditional blocked-body* pressure/Hessian at retained stages can constrain \(G_\beta,G_m\) when the chosen monitor and exact domain agree. The recent weak-coupling controlled-body blocks are not bounds on every complete marked row, nor do they automatically constrain all stages of an evolving history.
- **Missing physical inequalities:** a true connected \(\partial_m F\) lower estimate and \(\partial_\beta F\) budget relative to the original \(\widehat W\), including off-center and overlapping marked contacts; the allowed same-history stiffness derivatives on the actual trajectory; and \(T\) on the common-root tube. QCD's traceless-ray pressure cancellation helps its own split control, but our exact scalar compensation cannot erase these terms. The actual fixed-coupling alternative still needs the signed one-component contact-subtracted slope or rigorous endpoint signs. A small \(O((\log N)^{-2})\) remainder at a guessed center is not \(o(N^{-1})\).

The rational replay tests a nontrivial signed two-background polynomial law with exact original determinant algebra, nonzero common normalization derivative, both crossed shooting directions, the exact common root and mixing coefficient. It is a logic control of this finite theorem, not the interacting Wilson integral or a gain in the project score. Source inputs: original RC at 437bce05fdfb2d49052d14d78b1ffa0555028145; grouped Ward–Sigma contact PR #238 d2523fc3f19e31023578dde473d782831036443c; November QCD bridge and pin in november_qcd_mass_bridge.md.
