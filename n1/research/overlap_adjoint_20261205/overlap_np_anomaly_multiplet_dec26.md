# Can the anomaly multiplet fix the NP maximal-helicity SUSY-action coefficient?

26 December 2026 UTC; Li Botao, operator; OpenAI Dot. Research-only. Companion to overlap_np_coefficient_rg_dec26.md. Focus on the pure N=1 SYM #946 local Ward construction; no new lattice score, no gauge integration. Result: the standard exact anomaly multiplet, Adler–Bardeen and NSVZ alone do not fix the needed mixed transverse amplitude. This is an explicit projector-based obstruction, not a proof that no other dynamical or nonrenormalization theorem can ever do so.

## 1. Distinct representations and normalizations

The input identity is, in the selected continuum candidate and subject to its local operator/Ward/vacuum hypotheses,
\[
q_d K_{abc}=u O_{dabc}+v(\epsilon_{da}U_{bc}+\epsilon_{db}U_{ac}+\epsilon_{dc}U_{ab}),
\quad
K_{abc}=\mathrm{Tr}(F_{(ab}\lambda_{c)}),\quad
O_{abcd}=\mathrm{Tr}(F_{(ab}F_{cd)}),\quad
U_{ab}=\partial_{(a}{}^{\dot\alpha}R_{b)\dot\alpha}.
\]
For \(\epsilon_{+-}=+1\) and the #946 conventions, \(q_-O_{++++}=\kappa\,\partial_+{}^{\dot\alpha}J_{+\dot\alpha+}\), \(\kappa=4v/u\), \(u\ne0\). The algebraic form is fixed; magnitude and nonvanishing of \(v\) need the mixed K–J pairing and its independent reader normalization.

The FZ current multiplet is a real vector superfield \(\mathcal J_{\alpha\dot\alpha}\); a scalar chiral anomaly superfield \(X\) obeys the schematic equation \(\bar D^{\dot\alpha}\mathcal J_{\alpha\dot\alpha}=D_\alpha X\). Its lowest scalar is \(x\), its spin-1/2 component is the gamma trace of the supercurrent, and its F-term contains the scalar trace of T and divergence of R. Primary source: *Supercurrent multiplet correlators at weak and strong coupling*, https://arxiv.org/pdf/1310.6897 Eqs.(2.1)–(2.3) for exact component normalization (their vector-superfield convention uses a factor −2). In pure SYM, \(X\) is proportional to the gauge-invariant chiral scalar \(\mathrm{Tr}W^\alpha W_\alpha\) modulo applicable operator mixing/improvements and anomalies.

Consequently the relevant dimension-four boson in that scalar F-term is \(\mathrm{Tr}F_{\alpha\beta}F^{\alpha\beta}\), or its real/pseudoscalar combinations \(F_{\mu\nu}^2,F_{\mu\nu}\widetilde F^{\mu\nu}\), plus auxiliary/EOM terms. This is *not* the independent Lorentz irrep (2,0) of \(O_{abcd}\). The spinor anomaly \(F_{\mu\nu}\sigma^{\mu\nu}\lambda\) is spin-(1/2,0), not totally symmetric spin-(3/2,0) K. The scalar anomaly multiplet's derivatives cannot promote its trace/spinor source to the maximal-helicity physical operator at the same dimension. For example a derivative of a dimension-three scalar has (1/2,1/2), not (2,0); two derivatives of it would have dimension five. Any dimension-four tracefree stress component T has Lorentz (1,1), not (2,0).

Action normalization of q and the Ward current fixes their universal charges, but not by itself the finite renormalization of O. Ordinary scalar gauge coupling differentiation inserts the scalar gauge kinetic operator, not an uncontracted \((2,0)\) curvature square. Metric variation inserts T, again a different Lorentz irrep. An operational action-normalized O can be defined by an independent anisotropic gauge kinetic source \(t^{abcd}\mathrm{Tr}F_{(ab}F_{cd)}\) or a supersymmetric source completing it. Its own renormalization/source counterterms, including finite normalization, require matching. A finite multiplicative O change \(O'=f(g)O\), \(K'=f(g)K\) leaves the Ward charges, ordinary gauge action and anomaly unchanged, and changes \(\kappa'=f(g)\kappa\). Even after fixing f by a given physical prescription, the independent amplitude described below must be computed. This rules out extracting the coefficient from a universal beta function without operator/source normalization information.

## 2. Explicit transverse obstruction

Work in Euclidean nonzero momentum p, discarding local contact polynomials only after choosing a common contact prescription or using separated tests. Let \(P_\mathrm{T}=\delta-pp/p^2\), \(P_\mathrm{L}=pp/p^2\). Lorentz/invariant vacuum covariance permits
\[
C_{\mu\nu}(p)=\langle R_\mu(p)R_\nu(-p)\rangle=P_{\mathrm T,\mu\nu}\Pi_T(p^2)+P_{\mathrm L,\mu\nu}\Pi_L(p^2).
\]
Then \(p^\mu p^\nu C_{\mu\nu}=p^2\Pi_L\), whereas
\[
p_\rho C_{\mu\nu}-p_\mu C_{\rho\nu}
=(p_\rho\delta_{\mu\nu}-p_\mu\delta_{\rho\nu})\Pi_T.
\]
Fourier i is immaterial here; match to #946 for signed pairing. The self-dual curl used by \(U_{ab}\) is a projection of the latter. Adler–Bardeen gives an operator identity for divergence R under its specified axial and topological normalization; even if the complete anomaly-anomaly 2pt were known, it would fix longitudinal \(\Pi_L\), not independent transverse \(\Pi_T\). Explicitly, \(C_{\mu\nu}\mapsto C_{\mu\nu}+P_{\mathrm T,\mu\nu}h(p^2)\) leaves all double-divergence identities unchanged but changes the curl. This is an ambiguity of the determining Ward equations, not a claim every h is realized by pure SYM.

Independent primary result confirms the separation even after all SUSY two-point Ward identities: https://arxiv.org/pdf/1310.6897 Eqs.(2.8a–c),(2.13a–c),(2.15a,b), Appendix A. Their general FZ parametrization is
\[
\langle j_\mu j_\nu\rangle=-(p^2\delta_{\mu\nu}-p_\mu p_\nu)C_{1R}(p^2)-\frac{m^2}{3}\delta_{\mu\nu}F_1(p^2).
\]
The longitudinal double-divergence is \(-m^2p^2 F_1/3\); curl reads \(\Pi_T=-p^2 C_{1R}-m^2 F_1/3\). Thus an anomaly-determined F part may enter the curl depending on parametrization; do not claim the entire anomaly contribution is zero. It cannot supply the independent C. In SUSY vacuum, \(C_2=C_{3/2}=C_{1R}\equiv C\), \(F_2=F_{3/2}=F_1=F_0\equiv F\), \(I_3=0\), and one independent complex form factor remains. This links transverse current, supercurrent, stress to one another, not to anomaly F. In particular a transverse source functional form factor shift C common to those three correlators preserves the two-point Ward constraints without changing trace/anomaly correlators. Even C and F together are FZ internal-current data; the mixed K–J form factor is an additional source/overlap outside that multiplet.

At a fixed non-null p, its rotation stabilizer is a diagonal \(SU(2)\). Vector-spinor J decomposes into spin 3/2 plus spin 1/2 copies; divergence and gamma trace map to spin 1/2. The symmetrized curl \(\mathcal C_{abc}=p_{(a}{}^{\dot\alpha}J_{bc)\dot\alpha}\) lands in \(\mathrm{Sym}^3(\mathbf2)\), spin 3/2. In the rest momentum frame p is an invertible spinor identification so this map is, up to scalar, the spin-3/2 projection; it annihilates all spin-1/2 subrepresentations by Schur's lemma. Likewise \(K_{abc}\) is a spin-3/2 source in this frame. The gamma-trace and conservation Ward relations leave the independent transverse spin-3/2 amplitude unprescribed. One-loop gamma-trace expression is independently exhibited in Hieda–Kasai–Makino–Suzuki, https://arxiv.org/pdf/1703.04802 §1 immediately after Eq.(1.3): in their conventions \(\gamma_\mu S^R_\mu=-3g C_A\sigma^{\mu\nu}\psi^aF^a_{\nu\mu}/(4\pi)^2+O(g^3)\). Their flowed supercurrent is Ward-normalized in gauge-invariant on-shell correlators. The displayed anomaly is physically distinct from \(\kappa\) and is a useful normalization cross-check, not its value.

## 3. NSVZ versus Adler–Bardeen and holomorphic coupling

Primary source Yonekura, https://arxiv.org/pdf/1004.1296, Eq.(5) axial identity; Eqs.(11)–(13) generalized current equation; Eqs.(23),(24) FZ relation and NSVZ; pure gauge discussion Eqs.(25)–(27). The proposed FZ anomaly W² coefficient is naturally the NSVZ numerator; in pure gauge the denominator still generates higher orders. His beta is for g², \(\beta_{\mathrm{NSVZ}}(g^2)=-g^4(3C_A)/(8\pi^2[1-C_Ag^2/(8\pi^2)])\), equivalent to \(\mu dg/d\mu=-3C_Ag^3/(16\pi^2[1-C_Ag^2/(8\pi^2)])\). He explicitly flags the subtleties of evanescent DRED supercurrent improvements and regulator dependence of interpreting the full denominator in the local anomaly equation. The standard one-loop AB coefficient applies to the specific axial current/topological density; no valid step equates it to the spin-(2,0) operator action coefficient or interchanges Wilsonian holomorphic and canonical physical couplings. The conventional trace-anomaly form \(\beta(g)/(2g)\,F_{\mu\nu}^2\) assumes canonical F normalization (different factor if F includes g and action has 1/g²); it is an insertion of the scalar action derivative, not the spin-2 tensor.

Therefore nothing here establishes \(\kappa(g)=c\,\beta(g)/g\), or \(\kappa(g)=c\,g^2\). Either can be arranged by a suitably chosen finite normalization when a nonzero coefficient is already known; to claim a physical relation use the fixed MOM/same-history definition and demonstrate dynamics. Nor does a trace-anomaly coefficient differing from one loop demonstrate a nonperturbative correction to qO. Exact SUSY of global charges and renormalized-composite transformations with mixing are compatible.

## 4. Alternative actionable mixed reader: bosonic O–T instead of K–J

Conditional on actual #946 local FZ Ward action, use \(q_+K_{+++}=uO_{++++}\). For a supersymmetric vacuum and a separated stress insertion,
\[
u\langle O_{++++}(p)T_{-2}(-p)\rangle=\langle K_{+++}(p)\,q_+T_{-2}(-p)\rangle.
\]
Here \(p=\mu e_4\), \(T_{-2}\) denotes lowest-weight transverse traceless spatial spin-two mode, the q polarization chosen highest-weight. The sign is positive because K is fermionic in \(\langle q_+(KT)\rangle=0\). If a different Euclidean Ward convention/correlation ordering is used, align those signs before any numeric conversion. The FZ transformation of T is a fixed derivative-linear combination of the charge-matched supercurrent (https://arxiv.org/pdf/1310.6897 Eq.(A.1d)); restricted to extremal weights and rest momentum, \(q_+T_{-2}\) has m=−3/2, so the gamma trace cannot enter. Its projection is a known nonzero Clebsch–Gordan factor times \(\mu\) times the selected current polarization, to be converted to precise #946 spinor and Fourier conventions. Thus a mixed bosonic O–T measurement can serve as an alternative reader of the same K–J amplitude, avoiding external fermionic mixed insertions; actual T contains gaugino terms and current matching is still required. This is a conditional exact Ward reduction, not a computed coefficient or new anomaly relation.

Potential numerical advantage: estimate the joint O,T two-point Gram of positive-time smeared operators; Cauchy–Schwarz gives \(|\langle O,T\rangle|^2\le\|O\|^2\|T\|^2\) for appropriately reflected tests, with nonzero reference denominator shown separately. A related K–J matrix gives an equivalent bound. Upper bounds cannot by themselves establish nonvanishing. Next run: check if existing same-history stress-tensor maps actually include the \((2,0)\) marked composite and common Ward normalization, derive matching at finite physical scale, and evaluate the transverse mixed form factor with error below first-loop scale using the companion RG proof plan. This is the remaining dynamical task. No NP coefficient is fixed by the anomaly multiplet alone.
