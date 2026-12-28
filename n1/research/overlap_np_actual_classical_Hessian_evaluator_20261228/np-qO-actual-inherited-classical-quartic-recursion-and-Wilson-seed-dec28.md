# Actual inherited classical gauge Hessian: finite-depth evaluator, and a true Wilson startup quartic component

This is a research note on the actual inherited classical scalar tensors needed by the previously reviewed determinant-fluctuation reduction, not a replacement classical action or a new fitted trajectory. The goal is to evaluate the concrete contraction \(\mathfrak h_E\) with the original classical recursion. Here we isolate a true explicitly known inherited Wilson startup component, compute its transmitted flat finite-lattice contribution with the exact original linear curvature row, and give a quantitative classical high-row history truncation algorithm. The total generated classical Hessian contraction is not yet evaluated.

## 1. Source and the actual recursion (no hypothetical r4 variation)

Primary November manuscript continuum-yang-mills-theory.pdf, repository yang-mills-group/OpenAI-informal-20261115, commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, blob 693327be07b624cd7c98344da10f6c6bab533fbb. Exact source pins: §7.3.1(7.1), §8.3.1(8.9)–(8.13), stationary row (8.15),(8.18),(8.19), §8.7.3(8.36),(8.37), §9.1(9.1)–(9.4), §9.5(9.22)–(9.25) printed pp.86–90, §9.5.3(3) choices before ratios, and Lemma16.1(16.1)–(16.3) pp.190–191. Re-read the actual text, including the **modified** top metric, not merely a model of it. Actual adjoint history uses this classical gauge recursion, with the one-loop row separate as in overlap_schedule_stationary_dec26.md blob 2aed01970a66f66d323d33ed362d1e66aabe5280 §§1–2; actual neighboring index choices and delayed tests in overlap_schedule_step_dec26.md blob 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 §§1–2. All numerical fixture conventions below use the primary unit Lie metric and literal coordinate path clover.

At an admitted step let \(\mu=1/L\). The actual input unmasked gauge scalar action is
\[
 A_f^{cl}=A_{\rm base}(U)+C_3r_3(U)+C_4r_4(U),\qquad
 A_{\rm base}=c_d\sum_p s(U_p)+\frac12\sum_p|\ell_U k|_p^2.
\]
Use the original C3/C4 finite-order canonical transported curvature-path arrays of (9.1); no reinterpretation of their actual coefficients. At fixed coarse log B the joint action includes the original κ noise term, and its Taylor parts in fine joint variables x and B are the literal \(P_2,P_3,P_4\) of (9.22). Let \(v_B=(A_0B,0)\) be the actual quadratic stationary response in centered joint coordinates, \(f_B=D_xP_3(v_B,B)\), and \(Q_0\) the actual gauge-completed flat stationary fine Hessian (all counting factors as in that equation). The actual stationary output log-coordinate tensors are
\[
 A'_2(B)=\frac12B^TK_0B,\quad
 A'_3(B)=P_3(v_B,B),\quad
 A'_4(B)=P_4(v_B,B)-\frac12 f_B^TQ_0^{-1}f_B.                   \tag{1}
\]
The stationary affine source enters these exact tensors, not a separate gauge-kinetic interpolation. The term \(r_2\) of the loop effective action is not part of (1) (Stationary history §2 explicitly says it does not enter the classical Hessian). All actual fitted wave/β normalization and scalar source compensation remain as in the earlier conditional mixed-fluctuation theorem.

The classical contraction \(\mathfrak h_E\) of that theorem is a linear functional of the output logarithmic tensors through order four. Its actual local scalar source has support on finitely many clover edges at root. To compute its left-coordinate Hessian \(K_s^{cl}=\partial^2_h A_s^{cl}(e^h e^{\epsilon B})|_{h=0}\) through external degree two, substitute the actual BCH polynomial
\[
 X=\epsilon B+h+\tfrac12[h,\epsilon B]
    +\tfrac1{12}[h,[h,\epsilon B]]
    +\tfrac1{12}[\epsilon B,[\epsilon B,h]]
\]
into \(A_2'+A_3'+A_4'\) and keep total degrees at most four. This determines the true numerical finite Hessian with the ordinary left representation; no separate nonlinear-curvature guess. The previous Hessian-reduction note supplies the exact raw O clover test, the E mirror polarization, and the contraction of the two series \(\sum_{r=0}^2 K_r^O:K_{2-r}^{cl}\). The true source fit is still subject to its separate mean-covariance and local marked weak model.

## 2. A quantitative finite-history recursion for classical cubic/quartic arrays at the same actual quadratic history

The complete original quadratic data \(K_0,A_0,Q_0\), centered frames and classical path conventions at a step depend on its actual gauge covariance history (Theorem8.1); fixing them preserves the given classical recursion. The output classical lift from the translation-summed closed logarithmic tensors is the original fixed linear lift of §8.5, with actual canonical path choices and signed permutations from §9.5.2. The cubic completion at fourth order is linear in the previously computed cubic row. No new arbitrary field redefinition is allowed.

With those fixed actual quadratic data, the dependence of \(r'_3\) on the incoming \(r_3\) is affine linear. The dependence of \(r'_4\) is affine-linear in \(r_4\), linear in \(r_3\) and quadratic in \(r_3\) (the quadratic part comes from the exchange \(f_B^TQ_0^{-1}f_B\)). This is immediate from (1): the classical cubic part cannot involve r4 at all, the degree-four term of C4r4 uses exactly its four linear curvatures, C3r3 is linear in r3 at both cubic and quartic order, and the exchange is bilinear in the linear sum \(f_0+f_3\). The original exterior lift and transported cubic completion preserve these assertions.

Primary (9.23),(9.24) establish the individual base, cubic, quartic and exchange bounds on their fixed external momentum strips, and the finite derivative/path norms in §9.5.2 take those into the actual (9.25):
\[
 R'_3\le C_{\rm step}(1+\mu^2 R_3),\qquad
 R'_4\le C_{\rm step}(1+\mu^2R_3+\mu^4R_3^2+\mu^4R_4).              \tag{2}
\]
Here \(C_{\rm step}\) can be the original triangle-bound constant of that proof (the component estimates and lift constants are included), not a different later numerical choice. In particular apply the explicit underlying linear and exchange bilinear estimates to two actual coefficient inputs within their original prescribed radii \(R_{3,*}(J),R_{4,*}(J)\). Their row-norm differences obey
\[
 \begin{aligned}
 \|\Delta r'_3\|&\le C_{\rm step}\mu^2\|\Delta r_3\|,\\
 \|\Delta r'_4\|&\le C_{\rm step}\big[
       \mu^2\|\Delta r_3\|+
       \mu^4(R_3+\widetilde R_3)\|\Delta r_3\|
       +\mu^4\|\Delta r_4\|\big].                                  \tag{3}
 \end{aligned}
\]
In the exchange difference use \(fQ^{-1}f-\tilde fQ^{-1}\tilde f
=(f-\tilde f)Q^{-1}f+\tilde fQ^{-1}(f-\tilde f)\); this keeps the true actual ordered stationary inverse and requires no new covariance approximation. The differences of the transported cubic completion are covered by the same linear map used in (2). These estimates compare actual row coefficients as computational variables, not probabilities of two independently changed fitted theories.

The original ratio selection §9.5.3 defines \(R_{3,*}(j)=2C_{\rm rec}(j)\), \(R_{4,*}(j)=5C_{\rm rec}(j)\) and \(C_{\rm step}(J,J')\le C_{\rm rec}(J')\). It explicitly takes the original ratios large enough that each powered input term in (2), at its prescribed radius, is ≤1/8 for either allowed transition. Define normalized errors \(e_3=\|\Delta r_3\|/R_{3,*}(J)\), \(e_4=\|\Delta r_4\|/R_{4,*}(J)\). Dividing (3) by the actual outgoing radii yields
\[
 e'_3\le\frac1{16} e_3,\qquad
 e'_4\le\frac3{40} e_3+\frac1{40}e_4,\qquad
 \max(e'_3,e'_4)\le\frac1{10}\max(e_3,e_4).                        \tag{4}
\]
The factor two from the difference of the quadratic exchange uses \(R_3+\widetilde R_3\le2R_{3,*}\). These constants use the triangle-norm proof of (2) for every displayed component; if an implementation only stores a bound for the total numerical tensor after cancellations, it must first supply those individual original norm constants as in §9.5 before using (4). This is exactly the original ratio budget, not an additional demand to enlarge a previously selected stage after the fact. At each step both actual and zero-restarted truncation stay within the prescribed radii by (2).

Thus a **finite classical tensor history approximation** at level s is available without evaluating an arbitrarily old high classical history: choose T>s, keep the actual full quadratic data at every level s,...,T, replace just the unknown old cubic/quartic tensors at T by zero in the numerical approximate recursion, and propagate (1) down to s with the exact original local maps. Compare to the actual tensors, not to a state with a changed action. The initial normalized difference is at most one, so the final normalized cubic/quartic error is at most \(10^{-(T-s)}\). The functional \(\mathfrak h_E\) at a fixed coarse reference s is bounded on these path/derivative norms: the finite clover Hessian has only finitely many link arguments and two external affine factors, and relative path lengths pay every derivative by the original \(n=3,4\) moments. Thus its error from this history cutoff is at most
\[
 C_{E,s}\big(R_{3,*}(J_s)+R_{4,*}(J_s)\big)\,10^{-(T-s)}.           \tag{5}
\]
Only a logarithmic number of recent classical steps relative to the desired accuracy is necessary; no approximation of the **actual full quadratic** history is implied. That history can be computed separately from the exact diagonal cumulative covariance (8.9)–(8.13), its physical counting factors and original path filters. If truncating its numerical kernels too, use their original uniform-depth analytic/positive-gap bounds and finite interval/inverse comparison, not (4), which assumes the quadratic data fixed. For the finite recent classical recursion each individual exponential path/Fourier truncation error can likewise be bounded by its original strip and path norms and propagated by finite polynomial continuity/inverse-resolvent identities. This is an actual computational error bound for classical high-row history, not a proof that an independently changed selected state has the same numerical source.

At one step the exact inherited part of the contracted classical Hessian can additionally be isolated **without** supposing those inputs vanish physically. Write \(f_B=f_0+f_3\), with f0 the base and block-noise covector, and f3 from the incoming C3r3. The difference between the full stationary polynomial and its base/noise-generated part is exactly
\[
 \begin{aligned}
 \Delta A'_3&=(C_3 r_3)(v_B)_3,\\
 \Delta A'_4&=(C_3 r_3)(v_B)_4+(C_4 r_4)(v_B)_4
         - f_0^TQ_0^{-1} f_3-\tfrac12 f_3^TQ_0^{-1} f_3 .
 \end{aligned}                                                    \tag{6}
\]
This is simply the exact algebraic decomposition of the actual recursion (1); the omitted base/noise part remains in the actual answer. By the same strip/derivative estimates of (9.23),(9.24) and affine moment functional, its contraction coordinate has bound
\[
  |\Delta\mathfrak h_E|
       \le C^{\rm mir}_{J,J'}\,[L^{-2}R_3+L^{-4}R_4+L^{-4}R_3^2].   \tag{7}
\]
The ratio choice gives control but only says each powered term is ≤1/8; it does not itself say the right side of (7) tends to zero along every original admissible variable-index schedule. No stronger new ratio condition is imposed now. The precise controlled deep-history conclusion is (4),(5), even without a new large-L vanishing assumption: ancient cubic/quartic inputs have exponentially diminishing effect, and the sequence of local generated base/noise/metric steps plus the exact quadratic history determines the classical tensor. This is not a proof that only the last step or a bare Wilson action suffices.

## 3. An actual explicit top Wilson startup quartic subcomponent

It would be incorrect to initialize \(\ell\) as merely a local scalar multiple at the bare level. Primary Lemma16.1 explicitly gives the top \(H=I\) but modified \(\widetilde H^{-1}=I+\varsigma\,d_2^*d_2\), and the true transported row (16.1),(16.2)
\[
 \ell_U k=c_\ell k + K_{\rm corr}(U),\qquad
 c_\ell=\sqrt{1-c_d},\qquad
 K_{\rm corr}=\sum_{\gamma}k_\gamma(U),
\]
where every actual correction term contains at least two plaquette chord factors, with the retained true path estimates of (16.3). Its transports and the initial cubic completion are part of the **actual** inherited r3/r4 and are not set to zero.

For SU(2) in the primary unit metric, write a unit plaquette quaternion as \(a+w\), \(s=1-a\), \(k=w\). Then exactly \(|k|^2=2s-s^2\). Expanding the actual Wilson-minus-base difference with the exact top row just given,
\[
 A_W-A_{\rm base}
 = (1-c_d)\sum_p(s_p-|k_p|^2/2)
       -c_\ell\sum_p\langle k_p,K_{{\rm corr},p}\rangle
       -\frac12\sum_p|K_{{\rm corr},p}|^2 .
\]
The first summand is a literal part of the original initial matching, starts at quartic degree, and has quartic Taylor tensor
\[
              \frac{1-c_d}{8}\sum_p|d_1 a(p)|^4 .                 \tag{8}
\]
Indeed \(s-|k|^2/2=s^2/2\) and \(s=|k|^2/2+O(|k|^4)\) at identity. The remaining row-correction pieces and the quartic completion of the actual cubic r3 lift remain in the total. Since the first summand has zero cubic Taylor term, the canonical cubic lift is unaffected by it, and its quartic tensor can be isolated exactly as a component of the total initial quartic log polynomial, independently of how the canonical r4 path lift represents that complete quartic tensor. In particular (8) is a **real inherited seed of the actual Wilson matching**, not a hypothetical variation of a chosen r4 coefficient as in the earlier sensitivity-only note. The physical fixed \(0<c_d<1\) is the original stage direct coefficient. It is not independently numerically selected here. The physical smooth collar correction is a separate source-free term; it is not inserted as a new unit classical r4 into (8).

This quartic-only tensor is transported at each classical Taylor recursion precisely by the degree-four direct stationary linear pullback \(v_B\) in (1). It never enters the cubic f_B or the cubic-completion/exchange dependence. Thus it can be traced through actual history without computing any nonlinear stationary predictor Taylor or curvature transports at higher order: it has four linear curvatures. The identity is about the actual **log Taylor quartic component**, not an assertion that one particular path coefficient remains attached to a single plaquette label in later arrays.

## 4. Exact first-step flat finite-lattice expression for its contribution to the Hessian contraction

Use the source conventions of the prior sensitivity note: coarse E source \(|L_1|^2-|L_2|^2\), \(L_1=F_{01}+F_{23}\), \(L_2=F_{02}-F_{13}\), with pure mirror Cartan external \(B_{01}=1/2,B_{23}=-1/2\), other components zero in one original T_i color coordinate. Let \(l_i\) now denote the two **coarse linear clover incidence columns** L_i as real unit coordinate row vectors (no extra 2; source Hessian supplies that factor), and \({\cal C}=d_1 A_0\) the actual fine stationary curvature response on the first step, in original native unit coordinates. Consider just the unit quartic tensor \(R_4^W=\sum_{p\in f}|d_1 a(p)|^4\) before its multiplier \((1-c_d)/8\).

On the coarse affine mirror test, the literal stationary curvature reproduction gives \(L^{-2}B\) on each fine plaquette. Fine mixed perturbations in the quadratic contraction are \({\cal C}h\). Differentiating the transported quartic tensor gives the exact transmitted sensitivity
\[
 h_E^{\rm trans}[R_4^W]=
    \frac{40}{L^4}\sum_{b\in\{01,23\}}|B_b|^2
     \left(\|({\cal C} l_1)_b\|_{\ell^2(f)}^2
               -\|({\cal C} l_2)_b\|_{\ell^2(f)}^2\right).          \tag{9}
\]
The factor matches the previous direct incidence calculation: source left Hessian at flat \(8t_s^{-2}\) in unit Lie generators e=2T, and the incoming quartic Hessian color trace at affine fine field \(5t_s^2 |B_b|^2/L^4\), hence 40/L⁴. The \(\epsilon^2\) coefficient in this contraction uses only source Hessian at zero; the inherited quartic-only coarse action begins at degree four. The BCH left-coordinate correction cannot contribute at this homogeneous degree (higher corrections in the logarithm would raise total degree). There is no scalar noise stiffness factor hidden in the color normalization.

For the exact original **unmodified flat metric** H at the bare input, \(G_f(q)=\Delta(q)^{-1}I\). Primary (8.9),(8.12),(8.15) express the first-step coarse \(K_0\) and the transverse fine response, up to a gradient killed by the curl. Use periodic gauge momenta p of a coarse integer side n, not the AP fermionic momenta. In midpoint link/plaquette conventions define \(\widehat p_i=2\sin(p_i/2)\), \(q_l=(p+2\pi l)/L\), and
\[
 b_l=b_L(q_l)^J,\quad
 f_{l,i}=b_l\frac{\widehat p_i}{\widehat q_{l,i}},\quad
 G'_i=\kappa^{-1}+L^{-4}\sum_l f_{l,i}^2/|\widehat q_l|^2.
\]
The line ratio is understood by its exact sinc limit. The midpoint phases cancel the alias line phase as in the primary physical counting convention: \(\sin(Lq_i/2)=(-1)^{l_i}\sin(p_i/2)\) and the midpoint endpoint phases supply the same sign. Thus the f_{l,i} are real. Put \(E_i=1/G'_i\) and \(K_0=E-E\widehat p\widehat p^TE/(\sum_i E_i\widehat p_i^2)\) for p≠0. Then the required actual curl on any column \(h(p)\) is
\[
 ({\cal C}_l h)_{ij}=
  \frac{iL^{-4}}{|\widehat q_l|^2}
   \left[ \widehat q_{l,i} f_{l,j} (K_0 h)_j
         -\widehat q_{l,j} f_{l,i} (K_0 h)_i\right].               \tag{10}
\]
This is the actual flat response up to a harmless gauge gradient, killed by the displayed fine curl. The rooted/tree correction is not being used as a different predictor. The zero p contributes zero, since every clover incidence source h there vanishes.

The Fourier coarse clover incidence column for plane a=(i,j), after a common imaginary phase, is
\[
 h_a(p)=\cos(p_i/2)\cos(p_j/2)
              [\widehat p_i e_j-\widehat p_j e_i].
\]
This follows by averaging its four positive plaquette incidence rows at the corresponding corners. Fine physical counting gives Parseval factor L⁴/n⁴ for the aliased extension from one coarse Fourier column. In (9), cross terms between two complementary source planes vanish in the full p,l sum by reflecting one of their exclusive axes; output plane amplitudes get the same sign in both factors. Axis permutations average the remaining sum into
\[
 \boxed{\quad
 h_E^{\rm trans}[R_4^W]
 =\frac{10}{n^4}\sum_{p\ne0}\sum_l
 \left[\frac13\sum_{(b,a)\,\mathrm{identical\ or\ complementary}}
      |({\cal C}_l h_a)_b|^2
     -\frac16\sum_{(b,a)\,\mathrm{sharing\ one\ axis}}
      |({\cal C}_l h_a)_b|^2\right].
       \quad}                                                     \tag{11}
\]
Here sums run over all six ordered pairs of increasing planes of the indicated kind (six identical, six complementary, twenty-four sharing), after physical orbit weighting. All p,l are original discrete modes on that flat periodic geometry. The desired explicit inherited Wilson contribution to the very first actual stationary quartic action Hessian is (11) multiplied by the actual stage's \((1-c_d)/8\). This finite sum evaluates a true startup subcomponent, not the other nonlocal transported startup pieces, subsequent classical generation, or the total h_E.

## 5. What happens to this actual bare seed at a fixed coarse reference as cutoff increases

There is an exact cumulative version of (10) for the linear transport of this quartic-only bare seed through the full original sequence. Let \(M=M_{s,N}\) be the actual dilation from finite bare N to fixed coarse level s. The original cumulative filter \(f_{1,M}\) and diagonal G_s are exactly (8.2),(8.9)–(8.13), including every added noise term; they are not a replacement with constant ratios. The linear stationary curl from coarse h to the original bare field is
\[
 {\cal C}_{s,N,l}h
   = d_1(q_l)\,M^{-4} G_N(q_l) f_{1,M}(q_l)^* K_s(p) h,
       \qquad q_l=(p+2\pi l)/M.                                   \tag{12}
\]
Proof: compose the actual adjacent A0 columns modulo gradients. Those gradient differences disappear after the fine curl because the primary \(d_1A_0=\Psi d'_1\) sends gradients to zero curvature. At each intermediate momentum, \(K_r G_r v=v\) when \(q_r^*v=0\), with transversality supplied by the adjacent filter identity \(f_1d_0=d'_0 fe\) and \(K_{r-1}q=0\). Thus every intermediate \(K_r G_r\) cancels on the needed argument, modulo the already removed gradients, and the physical L^-4 counting and actual filters telescope as stated. This is also the ordinary linear conditional mean composition for the original Gaussian history. No changed gauge predictor is inserted.

The actual bare unit quartic logarithmic seed passes linearly down along precisely these classical responses: at each step it enters only \(P_4(v_B)\), not the cubic exchange; transport is defined on its quartic polynomial, independently of the chosen path lift. Thus replace L⁴ and \(\mathcal C\) in (9) by M⁴ and \({\cal C}_{s,N}\). The explicit uniform cumulative alias estimates (8.5),(8.6) give \(\|d_1(q_l)\|≤ C(1+|l|)/M\), \(\|G_N(q_l)\|≤ C M^2/(1+|l|)^2\) for l≠0, and \(\|f_{1,M}(q_l)\|≤ C_{J_s}M\omega_{J_{s+1}}(l)\). The actual coarse analytic precision \(K_s(p)\) is bounded at fixed observation order and has its quadratic zero at p=0 by (8.10)–(8.13). Principal pole cancellation on the curl row follows from this zero, or the actual (8.18) principal stationary factor. Consequently
\[
 \|{\cal C}_{s,N,l}(p)\|\le C_{J_s}M^{-2}
       \frac{\omega_{J_{s+1}}(l)}{1+|l|}\quad(l\ne0),
 \qquad \|{\cal C}_{s,N,0}(p)\|\le C_{J_s}M^{-2}.
\]
All squared aliases sum uniformly since J≥6. For the finitely many fixed source clover row columns \(h_a\), their cell Parseval fine norm squares are bounded by \(M^4/n^4\sum_{p,l}|{\cal C}_{s,N,l}h_a|²\le C_{J_s}\), uniformly in finer depth and period (the coarse clover h is bounded). The M^-4 in (9) then gives
\[
 \left|h_E^{\rm trans,bare}[R_4^W]\,(1-c_d(J_N))/8\right|
                \le C_{J_s} M^{-4}.                              \tag{13}
\]
The top multiplier is between zero and 1/8 by the true top metric choice. Thus at every fixed actual coarse reference in the cutoff-first limit this **explicit genuine bare local quartic seed** disappears as \(M^{-4}\), without varying the selected κ or β. Other inherited cubic-mediated and newly generated classical quartic terms must still be included, and at finite depth may dominate. The previous contraction argument (4),(5) applies to the rest of old classical high rows once the actual quadratic data are fixed. Neither statement makes the current local generated h_E vanish or determines its total limiting sign.

## 6. A tractable exact discrete flat fixture and limits of what it tests

The accompanying checker check_np_actual_inherited_Wilson_quartic_flat_fixture_dec28.py directly implements (10),(11) with the actual one-step centered L-box and bare Wilson flat precision; no alternative Gaussian averaging law is chosen. It uses positive periodic gauge momentum reflection/permutation orbits with exact multiplicities (zero and Nyquist multiplicity one), full fine centered aliases, midpoint real line ratio, and directed component interval arithmetic from Machin π and Taylor sine/cosine to the final signed discrete sum. Inputs L=3, J=6, n=96 and κ=1 are **structural unmasked flat Fourier arithmetic fixtures** of the primary formula, not a manifest of the selected full Common ratio/noise/period/delay (in particular no claim that L=3 satisfies all required large-ratio hypotheses). They do not use an invented physical β. The original positive direct multiplier (1−c_d)/8 is kept symbolic. This is a computation on the actual first-step flat kernel formula transmitting the actual explicit Wilson startup quartic component, not merely a repeat of the ambient hypothetical row direction rank test. It is still only one genuine algebraic component, not the entire inherited r4 tensor or the full stationary Hessian h_E.

The complete actual generated coarse classical tensors from (1) have not yet been numerically supplied for the selected family. Other true startup transport/cubic-completion pieces, modern base/noise metric quartic generation and the actual cubic exchange all matter. The finite-depth classical recursion and explicit seed estimate identify their actual role and computational target, not the sign or value of their combined physical weak correction. The previously verified isolated forward noise and guard results do not depend on a numerical evaluation here. No paired-reference mean-symmetry binding, full physical singleton inverse, qO coefficient, or grade is inferred from this classical fixture.


### Exact directed arithmetic results and independent review

The final portable checker bytes were run on real finite periodic flat lattice fixtures, with complete actual alias sums and no continuum momentum replacement:

* L=3,J=6,n=8,κ=1: 69 nonzero momentum orbits, total discrete weight 4096; transmitted row [0.000460989575028488, 0.0004609895750295011].
* L=3,J=6,n=32,κ=1: 4844 nonzero orbits, total weight 1048576; [0.00045601835387914385, 0.0004560183538802028].
* L=3,J=6,n=96,κ=1: 270724 nonzero orbits, total weight 84934656; [0.0004560183538788766, 0.00045601835388046804].

The actual explicit initial local mismatch contribution multiplies these structural flat numbers by the true symbol (1−c_d)/8, not by an independently chosen numeric direct-coefficient value. The entire other initial transport remainder and all generated stationary classical terms remain outside these intervals. The geometry/κ fixture is not the selected original large-ratio physical history.

Independent 944math accepted §§1–6 after primary recursion/ratio review, including normalized fixed-actual-quadratic difference contraction 1/10, the actual top modified metric correction and true quartic local mismatch, physical Parseval/color normalization, symmetry weights, uniform cumulative curl alias estimate and bare seed M^-4 limit. Independently replayed the final arithmetic checker at n=8 (exit zero, identical interval above) and audited directed arithmetic, finite sum bounds and zero/Nyquist mode parity. The n=32 and n=96 runs are author executions of the same final bytes, not claimed independently replayed at those sizes. No physical h_E, fitted source or grade accepted. Independent same-family mathematical review, not external refereeing.
