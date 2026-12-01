# An extensive phase loss on the actual raw Wilson–Majorana history

Issue #138, task `cliff40-04`, C15, PR #274. Input `27703e60f87b0c81f45105b621154eae2a89afbb`, issue assignee Renko6626. Local mathematical contribution by OpenAI Codex. The theorem concerns the scalar complex history measure itself and the real logarithmic derivative of its normalized density. All integrals include the entire label set and all integrated gauge fields. The total variation in the theorem takes the absolute value of the density on that original labelled history space, before any labels or fields are marginalized.

## Statement

Use any nonempty finite sequence of exact steps of the declared calendar, compatible periods with terminal sides at least three, original thermal spin structure, and bare mass \(m\ge0\) in the model under consideration. Let \(t=\beta_{\rm last}\,p_{\rm last}>0\) be the *physical* final gauge-noise strength. Pick an independent set \(S\) of terminal vertices (no bond between two vertices of \(S\)); mark exactly one positive outgoing edge \(e_x\) at each \(x\in S\). Each marked edge has its own star, even if several stars share an unintegrated neighbor. For a vertex-disjoint matching at positive density, take the Cartesian product of \(\{0,3,\ldots,3(\lfloor N_i/3\rfloor-1)\}\) in each terminal period \(N_i\), with every marked edge in direction 1. The cyclic gaps in each nontrivial coordinate set are at least three. Thus \(k=|S|=\prod_i\lfloor N_i/3\rfloor\).

Choose an arbitrary real base \(V\) and arbitrary unit real color axes \(n_x\). Marked links are \(Z_{e_x}=\exp(r n_x\cdot\sigma)V_{e_x}\), other links are real and equal to \(V_e\), with fixed \(r>0\). The matrices \(\sigma\) are the fundamental Pauli matrices. Let \(\mu_Z\) be the original unnormalized empty-source complex measure on the entire compact gauge/tag history after the Berezin integrations at zero terminal spinor. Write \(D_0(Z)=\int d\mu_Z\) and \(T(Z)=\int |d\mu_Z|>0\).

1. For **every** real base,
   \[
   |D_0(Z)|\le \rho(t,r)^k T(Z),\qquad
   \rho=1-e^{-2t(7+\cosh r)}
       (1-|\varphi(t\sinh r)|)<1,                                  \tag{1}
   \]
   where \(\varphi(s)=\tfrac2\pi\int_{-1}^1e^{isu}\sqrt{1-u^2}\,du\).
   For each fixed deformation the denominator is nonzero on an open dense set of real bases. There the original normalized complex law has total variation at least \(\rho^{-k}\). For a common cap \(0\le r_x\le R\) and \(t\sinh r_x\le1\), allowing individual widths, its lower bound is
   \[
     \|\mu_Z/D_0(Z)\|_{\rm TV}
       \ge \exp\!\left(\frac{e^{-2t(7+\cosh R)}}{16}
                            \sum_{x\in S}(t\sinh r_x)^2\right).       \tag{2}
   \]
   Here total variation is the mass of the variation measure.
2. The exponential loss persists for **all sufficiently large** final strengths at any fixed \(r>0\), including varying earlier strengths and scale ratios. Put
   \[
      Q_r=\left(1+\frac{\sinh^2r}{(7+\cosh r)^2}\right)^{-3/4}<1.
   \]
   For every \(q\in(Q_r,1)\) there is a finite \(t_0(r,q)\) such that \(|D_0(Z)|\le q^k T(Z)\) for all \(t\ge t_0\), all volumes and all such histories. Combining with (1) on compact strength intervals gives an exponent uniform for \(t\ge t_*>0\) at fixed \(r\).
3. At every **real** target let \(\nu_V=\mu_V/D_0(V)\). Use left target derivatives along \(V_{e_x}(s)=e^{is n_x\cdot\sigma}V_{e_x}\). Denote the full-history score of the final kernel by \(s_x=\partial_s\log K\), and its posterior-centered version by \(s_x^\circ=s_x-E_{\nu_V}s_x\). For real scalars \(b_x\),
   \[
       E_{\nu_V}\big(\sum_x b_x s_x^\circ\big)^2
       \ge c(t)\sum_x b_x^2,
       \qquad c(t)\ge \tfrac14t^2e^{-16t},\qquad
       \liminf_{t\to\infty}c(t)\ge 3/128.                         \tag{3}
   \]
   A valid \(c(t)\) is specified below. Thus the derivative of the normalized raw-history density in the simultaneous unit direction has root-mean-square size at least \(\sqrt{k c(t)}\). This concerns the Fisher information of the *posterior family* in terminal coordinates. The Fisher information of the marginal scalar \(D_0(V)\) is a different quantity.

## Original measure and allowed gauge changes

At the input head, `actual_massive_history_tube.md`, §§ “Inputs and order of integration”, “Signed scalar and quadratic”, and “A zero-free tube around every real retained field”, proves positivity of the following finite measure. Denote by \(d\alpha\) its actual scalar history weight *before* the final gauge noise. It contains the bare Wilson weight, the full real gauge Haar and finite counting measures, every stage's site-then-bond likelihood, every preceding normalized gauge kernel on its own successive fields, and the scalar
\[
 f=\det(c)^{1/2}\frac{\operatorname{Pf}(C_f M)}{\operatorname{Pf}(C_f)},
 \qquad M=D_W(m;U_0)+q^Tc^{-1}q .
\]
Here \(q,c\) are composed from the signed-seam physical \(Q_i/\sqrt3\) and the \(I/3\) contacts, using the actual expanded incoming field for each ratio-three substep in its gauge stage. For \(m>0\), \(f>0\). At \(m=0\) the Pfaffian polynomial is nonnegative by continuity, and strictly positive on a positive-measure neighborhood of the trivial bare gauge field because the bare thermal shift gives a strictly positive Hermitian part there. Summing the physical likelihoods gives one and the intervening noises are everywhere positive, so \(0<\alpha(1)<\infty\) also at zero bare mass. This scalar is defined without inverting a singular history at \(m=0\). This argument gives no input at a general negative critical mass.

Write \(h(W)=\operatorname{tr}_{\mathbf 2}(W)/2\), \(Z_t=\int_{SU(2)}e^{t h(w)}dw\), with probability Haar. Then
\[
   d\mu_Z=d\alpha\,K(Z),\qquad
   K(Z)=\prod_e Z_t^{-1}e^{t h(Z_e P_e^{-1})}.
                                                                    \tag{4}
\]
The real \(P_e\) is the original prediction on the held last incoming field and actual tags. The physical penalty's constant \(e^{-t}\) cancels exactly against the same constant in the one-bond Haar normalizer. Equation (4) keeps one \(Z_t^{-1}\) per bond.

To rotate terminal roots \(g\), extend the prescribed vertex values successively in reverse calendar order to the preceding lattice, choosing identity at unspecified sites, and matching values at the embedded roots. At intermediate fermion substeps within each gauge stage use the restriction of that stage's incoming transformation to each embedded sublattice. An expanded link or signed transport transforms at its endpoints by cancellation on the constituent path. Thus writing \(R_i\) for the sitewise adjoint action on the spin/color fields, \(A_i\mapsto R_iA_iR_{i-1}^T\), \(q\mapsto R_n qR_0^T\), \(c\mapsto R_n cR_n^T\), and \(M\mapsto R_0MR_0^T\). Each \(R_i\) is orthogonal of determinant one, commutes with the spin charge, and respects the scalar thermal seam. Pfaffian congruence preserves the oriented ratio even at a zero. The bare gauge density is invariant. On unchanged discrete labels every stage likelihood is invariant and every predictor transforms by its endpoints, hence every earlier traced discrepancy is conjugated by its initial-site gauge. Product Haar is invariant under these fixed translations. This proves invariance of \(d\alpha\); only the final \(P_{u v}\mapsto g_u P_{u v}g_v^{-1}\) need appear in (4). The proof works for arbitrary different legal \(3^{j_i}\), with all distinct intervening fields present.

Insert independent probability-Haar \(g_x\) only for \(x\in S\), identity elsewhere. For any integrable payoff, the pushforward of \(d\alpha\,dg\) by the just-described change of its history variable is \(d\alpha\). In particular the two integrals of \(K\) and of \(|K|\) are **separately preserved** in that presentation. A bound on their ratio there is a bound for the original history, without a possible loss from projecting auxiliary gauges. When using score payoffs one evaluates each at that same transformed history.

## Proof of the phase bound

Fix the original history before the additional root integration. Each incident edge touches exactly one selected root or none. Its transformed trace is \(h(Z_{uv}g_vP_{uv}^{-1}g_u^{-1})\). Consequently the factor outside the stars is real positive and each star has a single Haar variable. Seven incident factors per star stay real; the moved outgoing edge has
\[
     W=V_{e_x}P_{e_x}^{-1}g_x^{-1}
       = a_0 I+i\,a\cdot\sigma,\qquad
     h(e^{r n_x\cdot\sigma} W)=a_0\cosh r+i(n_x\cdot a)\sinh r .
\]
The real exponent \(H_x(g_x)\) of the star is bounded in absolute value by \(d_* = t(7+\cosh r)\). Its tilted probability density \(e^{H_x}/\int e^{H_x}\) therefore dominates \(a_*\,dg_x\) with \(a_*=e^{-2d_*}\). For Haar \(g_x\), \(W\) is also Haar and \(X=n_x\cdot a\) is a coordinate of a uniform point on \(S^3\). Its density is \((2/\pi)\sqrt{1-u^2}\) on \([-1,1]\); equivalently, integrate the three-dimensional spherical slices in the latitude coordinate. Since this density is positive on the interval interior, \(e^{isX}\) is nonconstant almost surely for \(s\ne0\), so \(|\varphi(s)|<1\) by the equality condition for the triangle inequality. Subtracting the Haar minorant from the tilted probability leaves a positive measure of mass \(1-a_*\), giving a normalized star phase modulus at most \(a_*|\varphi(t\sinh r)|+1-a_*\). Multiply these ratios at fixed history, then use the triangle inequality in the outer positive measure. This gives (1) with the *same* integrated \(T(Z)\).

For \(|s|\le1\), symmetry gives \(0<\varphi(s)=E\cos(sX)\) and \(1-\cos y\ge y^2/4\) on \([-1,1]\) by the alternating Taylor bound. Rotational symmetry gives \(EX^2=1/4\). Thus \(1-|\varphi(s)|\ge s^2/16\). Apply (1) separately to each star, use its actual \(r_x\) and \(1-u\le e^{-u}\), to obtain (2).

At fixed real boost coefficients let \(B_e(z)=\exp(z r_e n_e\cdot\sigma)\). Finite compact domination shows \(z\mapsto \int D_0(B(z)V)dV\) is entire. For purely imaginary \(z\), all these boosts are compact and fixed left translations preserve the product target Haar. The original final kernel has unit Haar mass, so the entire function equals \(\alpha(1)>0\) on the imaginary axis and therefore also at \(z=1\). For fixed \(B=B(1)\), the function \(V\mapsto D_0(BV)\) is real analytic on a connected compact real group, by the entire trace exponential and compact domination in local complex charts. Its nonzero integral gives a nonempty open nonvanishing set and the real analytic identity theorem makes that set dense. Thus the TV obstruction is realized by genuine normalized histories at each finite geometry for any positive width.

## Proof at late strengths

Here all stars use the same fixed \(r>0\). Identify a star gauge with a real unit four-vector \(q\). Every compact incident trace is real linear in \(q\) because both multiplication by a fixed quaternion and quaternion conjugation are real linear. The marked trace formula above has real and imaginary parts linear in \(q\) as well. The whole star is consequently \(e^{A\cdot q+i B\cdot q}\) apart from its positive fixed normalizers, with \(d=|A|\le t(7+\cosh r)\) and \(\lambda=|B|=t\sinh r\). For
\[
   F(z)=\frac2\pi\int_{-1}^1 e^{z u}\sqrt{1-u^2}\,du
\]
the exact modulus ratio is \(|F(x+iy)|/F(d)\), where
\[
  (x+iy)^2=d^2-\lambda^2+2iA\cdot B,\qquad x\ge0 .
\]
Indeed rotation invariance on real four-vectors gives the formula \(F(\sqrt{v\cdot v})\), which is entire in \(v\) since \(F\) is even. Equality extends to complex vectors by the ordinary holomorphic identity theorem in the four coordinate variables. From \(|A\cdot B|\le d\lambda\) one gets \(|(x+iy)^2|\le d^2+\lambda^2\), hence \(x\le d\). The unrestricted ratio \(|F(x+iy)|/F(x)\) is at most one.

When \(x\to\infty\), under the real tilt \(e^{x u}/F(x)\) times the coordinate law, \(Y_x=x(1-u)\) has normalized density proportional to
\[
        e^{-v}v^{1/2}(2-v/x)^{1/2}\mathbf1_{[0,2x]}(v).
\]
Dominated convergence gives convergence in total variation to the Gamma distribution of shape \(3/2\) and rate 1, also with convergence of every fixed moment. From the same change of variables \(F(x)\sim C e^x x^{-3/2}\) with \(C>0\). The gamma characteristic function is \((1+ih)^{-3/2}\) for Fourier factor \(e^{-ihv}\), by the gamma integral first for positive real rate and then by analytic continuation to its right half-plane. Total-variation convergence bounds the Fourier error uniformly in real \(h\), so
\[
       |F(x+iy)|/F(x)\le (1+(y/x)^2)^{-3/4}+o(1)
             \quad (x\to\infty),                                    \tag{5}
\]
uniformly in real \(y\).

Take any sequence \(t\to\infty\) and permissible star data and pass to a subsequence attaining its upper limit. If \(d\) stays bounded then so does \(x\), while \(|y|\to\infty\) from the real part of the equation for the square. The functions \(e^{xu}\sqrt{1-u^2}\) vanish at both endpoints and have uniformly bounded \(L^1\) first derivative for bounded \(x\). Integration by parts gives \(F(x+iy)\to0\); \(F(d)\ge1\). If \(d\to\infty\) and \(d-x\to\infty\), the radial ratio \(F(x)/F(d)\to0\). To see this, monotonicity reduces \(x\le d/2\) to \(F(d/2)/F(d)\to0\); for \(d/2\le x\le d\) use the real asymptotic above with \((d/x)^{3/2}\le 2^{3/2}\). In the remaining case, on a further subsequence \(d\to\infty\) and \(d-x\) is bounded. Then \(x/d\to1\),
\[
        y^2=\lambda^2-(d^2-x^2),\qquad
        \lambda/d\ge\sinh r/(7+\cosh r),
\]
so \(\liminf |y|/x\ge\sinh r/(7+\cosh r)\). Use (5) and \(F(x)/F(d)\le1\). Every subsequential upper limit is at most \(Q_r\), implying a uniform threshold \(t_0(r,q)\) by contradiction. Multiplication at fixed history and outer integration give the asserted late-strength estimate.

## Proof for the real normalized terminal scores

At a real target use the same real gauge augmentation and hold the original history. In this extended *real posterior*, the conditional \(g_x\) are independent, each with density \(e^{A_x\cdot q}/F(d_x)\) against uniform \(S^3\), \(d_x=|A_x|\le8t\). On the transformed history the true derivative of its kernel is \(s_x=-t n_x\cdot a\), since differentiating the marked compact halftrace gives the indicated component. The derivative of the log posterior density relative to the scalar prior is \(s_x-E_{\nu_V}s_x\), by differentiating under the finite compact integral. Rotational invariance makes \(n_x\cdot a\) a unit linear functional of \(q\).

Write \(\Sigma_d\) for the four-vector covariance of uniform \(q\in S^3\) tilted by \(e^{d q_0}/F(d)\), and choose
\[
                  c(t)=t^2\inf_{0\le d\le8t}\lambda_{\min}(\Sigma_d).
\]
For any unit linear functional \(X\), the variance is \(\inf_c E(X-c)^2\); the real conditional density dominates \(e^{-16t}\) times the uniform measure, giving variance at least \(e^{-16t}/4\). Independence yields the lower bound for the conditional variance of \(\sum_x b_xs_x\); total variance adds a nonnegative outer term. The extended posterior reproduces the original joint score law by (4) and equivariance, proving (3).

For the late lower bound, \(\Sigma_d\) has axial eigenvalue \(\operatorname{Var}(Y_d)/d^2\) and three transverse eigenvalues \(E(1-q_0^2)/3\), by rotations about the tilt. The preceding gamma limit gives \(\operatorname{Var}(Y_d)\to3/2\) and \(d E(1-q_0^2)=2EY_d-EY_d^2/d\to3\). Consequently \(d^2\lambda_{\min}(\Sigma_d)\to3/2\). If \(t\to\infty\) and \(0\le d\le8t\), bounded \(d\) gives \(t^2\lambda_{\min}\to\infty\) by a compact Haar minorant; diverging \(d\) gives \(\liminf t^2\lambda_{\min}\ge(3/2)/64\). This proves the claimed uniform asymptotic floor. Equations (1)–(2) concern simultaneous complex deformations of the actual labelled-history integral. Equation (3) concerns the true real-target marks under the full posterior. They require no independence of the physical predictors or any unproved spatial mixing of the remaining fields.

## Physical sources, source pins and scope

All physical source words can still be inserted in the unintegrated Berezin history, with any intermediate and terminal arguments retained. For the original linear rows \(F_0\) the exponent at nonsingular histories contains \(+\eta^TF_0 M^{-1}q^Tc^{-1}\chi\) and \(-\eta^TF_0 M^{-1} C_f^{-1} F_0^T\eta/2\), together with the original retained quadratic. A gauge change transforms all slots in an insertion jointly. Use the raw Berezin polynomial on singular histories. The empty-source scalar alone defines (4); the physical signed partition after terminal-spinor integration and its source numerators keep their original normalization.

* `cfdabc5d342474f46eaf425c24367afaa7c2d2e3:n1/research/october_recovery_20261125/ROUTE.md` §§0–1 gives the calendar. `72cd7b4a952082f23555239bfa7ea9eef3b4bca4:n1/research/october_route_20261125/w2_fermion_block/composition_and_normalization.md` (1), (5), (8)–(10) and `dcca26f87e9dd50114da3be53f0aa06591ec14cc:n1/research/cliff40_20261126/01/composed_kernel_and_gap.md` (1), (4)–(8), (11)–(13) fix the physical kernel, Pfaffian and contacts. `82be13a88f2fc0b8f30fa39f2201da0fc538b63f:n1/research/stage30_20261124/wilson/ward/current_and_ward.md` (1)–(5) fixes the bare action and thermal sign.
* October `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `YM/RG/Block.lean` 36–79, 114–136, 146–155 defines the prediction, actual choices and unit-mass physical noise. `YM/Branch/Covariant.lean` 56–67 proves same-label likelihood invariance and endpoint predictor covariance. At our input pin, `all_active_haar_star_20261201.md` §1 supplies the one-stage Haar-star identity, and `actual_massive_history_tube.md` gives the bare-history signed scalar and sparse estimate (2). The results here concern extensive loss **after** the held data are integrated.
* `a901387556ac578738baa8c5e0c5360bcc865656:n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md` §§1–2 locates the recipient supported-coefficient problem. November `yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/QCD/Garden/Shrine.lean` 13–20 requires an actual family and price; `proof/YM/QCD/Rudder/Grove.lean` 44–58 prices complete tail and petal spans and sums them. A proof importing one volume-independent raw-history TV multiplier on a full per-link tube fails already on the positive-density matching above. For each permitted fixed history length and strengths, enlarging compatible periods increases the matching. The late statement also applies directly at any changing calendar stages whose last strengths and terminal matching sizes grow, without comparing their growth rates.

A complex scalar zero at a prescribed base, divergence of a particular Majorana numerator, and a lower bound on an individual distant score covariance remain separate questions. Oscillations can cancel inside an observable-specific regrouping. The extensive score floor on a matching also allows a diagonal covariance, so it supplies no lower bound on a distant determining read. Proving an exponentially priced gauge-read decomposition for the resulting physical source tensors remains open.
