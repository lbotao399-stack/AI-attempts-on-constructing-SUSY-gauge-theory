# Actual uncentered high supercurrent Ward scalar: exact shell ledger and remaining dim6 obstruction

Signed /root/np_coefficient_rg, Dec27. This is an original native uncentered shell result for the selected common (e=0) theory, not a claimed nonzero condensate or new grade. It leaves the signed fixed-reader NLO and ordinary dim6 Wilson computations unchanged.

## 1. Exact native pin and a stronger uncentered consequence

Read Symmetry blob 3d37f7dc1b91786a7556e9a66f32785911267f97 directly. Its Lemma 2 proof, displayed (10), is uncentered before the last subtraction: for each actual thin shell (O(U;h)_o) and inner label
$
 Y_2=O(V';\varphi)_o-O(d_2,\psi)_o,
$
it constructs the complete tuned (d_{12}\in V_{\le\varpi}) and original scalar (N) with
$
\|[O(U;h)_oY_2-O(d_{12},\psi)_o-N]\|\le C P_q^C M_{0,q}^{-\theta+\epsilon},
\qquad \theta=\varpi+1-3\epsilon .
$
This is the original Generation §5 / Proposition 1 coefficient and scalar extraction, not an arbitrary subtraction defined by measuring the vacuum. The pin is Generation blob 702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1 and Short blob 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2. All independent singleton scalar conventions and retained packing terms are already accounted for. Symmetry Thm2(a) applies on exactly this same selected mixed family with (e=0). For odd inner field and outer current, both one-point means vanish by parity. The shell flux around each inner label vanishes in the vacuum when contracted with the actual current, including the lower odd subtraction (the shell support is away from both inner supports). Do NOT assert that any individual raw U component is a conserved current: the following equality is for their FULL signed linear combination with the physical current amplitudes.

For a physical odd field of weight \(\bar w=11/2\) (the dim6 target (\Psi=fFF\lambda)), take \(w_1=7/2,s=1/2,\varpi=6\). The condition of Symmetry Lemma 2 holds ((w_1+\bar w=9\ge7)). At each thin scale, after pairing the lemma with the vacuum and summing the normalized current constituents, the actual scalar (N_q) and complete read obey
$
\omega(O(d_{12},\psi)_o)+N_q=O(P_q^CM_{0,q}^{-7+4\epsilon}).
$
The constituent shell factors have been stripped and restored in the same linear combinations as Symmetry §5. One may instead retain each constituent error separately with its known bound; no termwise Ward assertion is needed.

Perform exactly the thin-piece integral of Symmetry (13)-(15): choose fixed unit-mass inner \chi,\psi and \phi=1 near both supports, expand the fixed physical test (g(z+a_q y)) to finite order (m) with the same remainder as (15), sum actual constituent label scalars before integrating. Define S_q(V;g) as the resulting original scalar sum, with \(a_q^{-4}\int dz\), current and input coefficients (\lambda_1,\lambda_2), and all Taylor coefficients (a_q^{|\gamma|}\partial^\gamma g(z)). No newly fitted scalar is used. The factor \(a_q^{-4}|\lambda_1\lambda_2|\le CM_{0,q}^{\bar w+s+2\epsilon}=CM_{0,q}^{6+2\epsilon}\) times the error in the absolute (10) gives (O(M_{0,q}^{-1+7\epsilon})) after absorbing its fixed P_q. With \epsilon=.01 this is (O(M^{-9/10})). Terms with \gamma≠0 have zero integrated scalar by exact translations and \int\partial^\gamma g=0; the original scalar is locally translation covariant in the same mixed family, with continuum translated thin labels defined by the same source lift. Equivalently average at grid translation and apply Lemma 3 profile Taylor including constant mode; no extra vacuum estimate for a non-grid scalar is required since the vacuum scalar is unchanged by translation.

The lower-field term B of Symmetry (15), before centering, has zero vacuum value **exactly** by Theorem 2(a) on each lower odd field. Thus the uncentered Ward scalar equality for the complete reference field lift (A_q(V;g)) of the term A is
$
\boxed{\ S_q(V;g)+\omega(O(A_q(V);g))=O(M_{0,q}^{-9/10}) .\ }
$
Here (A_q(V)) is the actual coefficient vector of the shell product's local label, after exactly the same finite profile expansion in Lemma 3 and truncating terms of total weight >6. All higher profiles removed in this truncation are controlled for uncentered one-point values too: the fixed uncentered high fields have finite continuous one-point values, and a derivative of a fixed profile integrates to zero. The lower Ward contributions can be kept as actual fluxes rather than any chosen representative of their centered action; adding an uncentered representative instead requires subtracting its own vacuum value explicitly. In either formulation the boxed estimate has no undefined lower scalar counterterm. This gives a genuine native high Ward scalar comparison using the actual uncentered estimate without invoking a general independent high-Legendre or high-field normalization theorem.

For general fixed odd \bar w≥7/2 the same proof gives the corresponding shell estimate at \varpi=\bar w+1/2 and the same absolute integrated exponent. The statement is in the mixed selected functional (or a separately jointly good family where these exact fixed-word Ward identities and absolute estimates hold), not arbitrarily chosen fibres.

## 2. Why this does not imply the fixed old primitive Y6 one-point value vanishes

Write \mu(V)=\omega(O(V;g_0)) for a normalized test. Translation invariance gives \omega(O(V;g))=\mu(V)\int g (derivative coordinates vanish). Let \mathcal N_6 be Symmetry's centered kernel and \pi:V_{\le6}\to\mathcal Q_6. Its exact Theorem 1 convergence proof (16) bounds \pi A_q, not the ordinary full vector; the paper explicitly says it does not use a bound on its representatives. In particular \mu need not vanish on \mathcal N_6: being zero for all *centered* separated tests only implies that a corresponding uncentered insertion acts as its vacuum number. Reflection positivity proves this on the actual common word domain: all tests of \bar O(n) against words vanish for n in the kernel, including the reflected test needed for the norm of \bar O(n) times any separated word. The uncentered insertion is therefore \mu(n) times the identity on those words; no assertion about a coincident unprescribed product is needed.

For any fixed linear splitting s of \pi choose numerical representatives of the actual centered shell vectors. Put n_q=A_q−s(\pi A_q) in the centered kernel. The boxed equality says
$
 S_q+\mu(n_q)=-\mu(s(\pi A_q))+O(M^{-9/10})
$
when \int g=1. The right side converges if \pi A_q does (the lower flux contributions are subtracted from the known centered Q map by the induction of Symmetry). If working with the FULL high-Q representative, add the lower Ward lift and its negative mean to the scalar S_q, preserving this equality exactly. Hence the full absolute Ward defect lives in the one-dimensional **sum** of scalar entries and centered-null one-point values. The existing proof does not evaluate this sum from a separately known quantity or prove its vanishing. Neither the original absolute remainder bound nor the exact uncentered reanchor Short(4) supplies \mu(n_q).

A convenient intrinsic quotient makes the exact obstruction transparent. Enlarge a high representative to (c,V) with field c·1+O(V). The uncentered null space for all separated tests INCLUDING W=1 is
$
\mathcal N^{abs}=\{(-\mu(n),n):n\in\mathcal N_6\}.
$
The new quotient is canonically isomorphic to \mathbb C⊕\mathcal Q_6 by (c,V)↦(c+\mu(V),\pi V). In these coordinates the original high supercharge is (0,Q) on the centered component and kills constants; the actual integrated thin shell converges in this absolute quotient, including its scalar coordinate zero with the quantitative rate above. For a fixed old uncentered representative Y of the same centered descendant direction, the compensation scalar is −\mu(Y), not automatically zero. This extends the native high Ward theorem to the absolute separated-word quotient without claiming a formula for an independent primitive scalar VEV.

This is a genuine nonidentification statement, not a physical change of scheme: for the FIXED original Short subtraction the functional \mu is fixed. The centered Ward equations and the zero scalar value of the *total* corrected Ward insertion cannot solve for its value separately. An independent computation of the original source scalars and null-coordinate contributions or of a full fixed-reference absolute read is necessary. An arbitrary additive constant is a demonstration of algebraic insensitivity, not an allowed change of the prescribed microscopic source.

## 3. Precise next dim6 read and comparison

For the literal old scalar (Y_6=f^{abc}\mathrm{Tr}_{Lor}(F^aF^bF^c)), the ordinary companion calculation identifies the classical (q\Psi) scalar and the first potential four-spin shift at g³, but actual high fixed-reference matching must determine the vector in the complete high physical quotient (all lower scalar and quantum EOM directions retained). If an actual coefficient theorem gives (\pi Q\Psi=c_Y\pi Y_6+\sum_j c_j\pi V_j), with c_Y≠0 and fixed original representatives, the exact native scalar Ward yields
$
 c_Y\mu(Y_6)+\sum_j c_j\mu(V_j)=-\lim_q(S_q+\mu(n_q)+\text{lower Ward compensations}).
$
The explicit n_q ledger is from the same original shell read; it is not a new fitted condensate. If the right side is proved zero (or bounded in controlled canonical relative units) by an INDEPENDENT full absolute scalar/identity matching, then the desired vacuum relation follows. In its absence there is no reason to set the displayed limit to zero. In particular ordinary classical color cancellation of a same-root Weyl deletion does not control the overlap D tail, all rare guards, and the uncentered high scalar matching. The physical dim6 reader remains the X6,Y6 combination derived in the independent ordinary calculations; no sign, nonzero condensate or intrinsic beyond-all-orders difference follows from the boxed shell identity alone.

The prior original scalar-only comparison is still valid (actual scalar-normalized reader differs from the physical reader by every power of g, with the identical NLO). It does not compute the scalar Ward ledger S_q at weight6 in a fixed old uncentered source, nor prove that the scalar-only identity coefficient is a canonical all-order perturbative sum. The next necessary quantitative supplier is precisely the fixed-reference uncentered shell scalar (including centered-null compensations) rather than another centered detector or low spectral witness.
