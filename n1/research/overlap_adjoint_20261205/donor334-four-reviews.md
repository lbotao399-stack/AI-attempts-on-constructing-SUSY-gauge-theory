# Independent review of four November donor-transfer notes

Reviewed commit `b644bdf9a1cd50a1fce544d0677f03ab09702950`, PR #334, directory `n1/research/overlap_adjoint_20261205/claude_donor_transfer/`. Donor source examined at `OpenAI-chiral-20261115@986dd35e0c0c930b90b0cd5886fb066ff7126be0`. The line numbers below refer to the reviewed blobs.

## Gauge weight

`gauge_weight_analyticity.md` · Git blob `5ea213fae915d09a6b4041fdf19d1b67adc2d0e1` · SHA-256 `a8c9848873e25bbd2b47332d90fa35d036db4ca780c99ec31cb8ab28924c91e1`.

Lines 18–25 pass. Positivity interchanges the Taylor moments with the exponential sum by Tonelli. A positive Taylor radius gives an exponential moment, hence strip holomorphy. Vanishing on the exterior forces the zero function, contradicting the positive value at the origin. The logarithm follows by formal exponentiation of the Taylor series. At lines 32–37 the affine lens coordinates have endpoint factors with arguments in a sector about the positive real axis on a neighbourhood of each interior real parameter. Their exponentials are uniformly bounded, so the Morera argument holds.

Line 58 needs correction. With $b=\|\psi'_0\|_2^2/\|\psi_0\|_2^2$ and $e=\|\psi''_0\|_2^2/\|\psi_0\|_2^2$, expansion of the autocorrelation and division by $\sin\theta$ give
$$
A=\theta_0^2\kappa=\theta_0^2(b-1)/6,\qquad
B=\theta_0^4(7/360-b/36+e/120),\qquad
\lim_{z\to0}R(z\theta_0)/z^4=B-A^2/2-A\theta_0^2/12 .
$$
The directed MPFR replay gives the following hexadecimal intervals, in order:
```
A       [0x1.0668c4d34dc8ep+1,0x1.0676cb09d4b6ep+1]
B       [0x1.2192c5368ad9ap+2,0x1.21fc57fe6e3dfp+2]
limit   [0x1.362ad3cab2c59p+1,0x1.36e138623de1p+1]
```
Thus the limit exceeds $2.42318$ and the proposed $2.4$ fails at arbitrarily small nonzero angles. The source `donor334-2mom.cpp` has SHA-256 `6e587b7b74f3a61f163f909e1cd4c256b1927ef2dc4e99e09589f92e37f8edc1`. Rebuild with C++17, MPFR/GMP, binary64, round-to-nearest arithmetic and contraction disabled. It encloses the first three squared $L^2$ norms after rescaling to $v=\theta/\theta_0$. On $255/256\le v\le1$ put $h=(\cos(v\theta_0)-\cos\theta_0)/\lambda$. Here $h^{-1}\ge125$ and $|h'|,|h''|<3$. For $Y=(\sin(v\theta_0)/\theta_0)\exp(-1/h)$ each of $|Y|,|Y'|,|Y''|$ is bounded by $40h^{-4}\exp(-1/h)$. The contribution of each squared tail is below $2^{-78}$. The other cells use outward interval rounding.

A uniform repair follows from line 12. Each positive central character coefficient contributes equal positive point masses on its torus weights. Normalizing at zero gives $W(\theta)/W(0)=\mathbb E\cos(K\theta)$ with $A=\theta_0^2\mathbb E[K^2]/2$ and $B=\theta_0^4\mathbb E[K^4]/24$. For $0<z=\theta/\theta_0\le1/10$ set $d=1-W(\theta)/W(0)$. The Taylor inequalities for cosine give $Az^2-Bz^4\le d\le Az^2$. Using $-d-d^2/[2(1-d)]\le\log(1-d)\le-d-d^2/2$ and $\theta^2-\theta^4/12\le2-2\cos\theta\le\theta^2$ gives
$$
-\frac{A\theta_0^2}{12}-\frac{A^2}{2(1-A/100)}
\ \le\ \frac{R(z\theta_0)}{z^4}
\ \le\ B-\tfrac12(A-B/100)^2 .
$$
Since $2.04<A<2.06$, $4.51<B<4.54$, $\theta_0^2<1/50000$, the absolute bound is $13/5$ on the entire interval, also at zero by continuity. The larger-interval claim $0.19$ in line 58 needs a separate certificate.

At the exact donor pin, `YM/CF/Vp929/Budget/Correction.lean:37–44,62–68` and `YM/CF/Vp929/Stage/API.lean:122–129` test holomorphy along complex coupling/activity curves on fixed gauge configurations. `YM/CF/Scree/Brief.lean:29–32,51–74` expresses IncX and Dark in terms of finitely many real link derivatives through the supplied order and weighted incidence sums. `YM/CF/Pastry/Puff.lean:14–15` defines Flour through even exterior support. These definitions resolve the uncertainty in line 54 for the three named predicates. Establishing their quantitative budgets for the physical gauge factor and controlling the complement in line 63 are open.

## Blocked mass and index

`blocked_mass_law_and_index.md` · Git blob `565ae206f158d1238cee0e285752067102bf394b` · SHA-256 `0e113ab337ac3c92b68d6e482bbc04de1233f1560481bb90122c79bdf3e95aac`.

The sandwiched defect in lines 13–27 follows by substituting $X=L-sQ^\dagger Q$, using $GL=LG=1$ and $Q\gamma_5=\gamma'_5Q$. Multiplication on the right by $\gamma'_5$ gives $2sm(1-m)Y_mY_m^\dagger$, positive semidefinite for $0\le m\le1$ wherever defined, with the stated massless limit. Onsite scalar spectral rescaling in line 19 uses $S=1$. For general $S=QQ^\dagger$, the normalized massless operator is $(1+sS)^{1/2}D'_0(1+sS)^{1/2}$.

The scalar axial law in lines 42–64 requires $QQ^\dagger=1$ (or a separately specified constant scalar coisometry factor). Completing the fine and coarse source contacts gives $a^{-1}1+\beta^2 QQ^\dagger$. For the E04 operator $Q=[3+(T_1+T_1^\dagger)/2]/4$ the matrix is $1+Q^2$ and depends on the gauge translations. Pulling the line 46 scalar operator through gauge integration requires additional justification for E04. For the physical coisometry, the homogeneous degree-two, equal-chirality contact-subtracted term transforms by $-1$ under $\alpha=\pi/2$ and vanishes when the index is divisible by four on the support. Finite Grassmann integration preserves polynomiality in $m$, giving divisibility by $m$. The equality $m_{\rm out}=Z_m m_{\rm in}$ for a local renormalized coefficient in line 62 also needs the extraction of that coefficient and the uniform renormalization construction. Lines 79–81 correctly record external inputs E1 and E2 for the full-support index claim. This is a finite-cutoff selection rule conditional on the stated index input.

## Majorana Fock projector

`majorana_fock_and_projector.md` · Git blob `78ce14c91b696035f4449b32c2fe4c63945200ff` · SHA-256 `b95e123cf36703c288d1b18b32486171ffeee906242e8f07e7f0d49703de1262`.

The ordered-subset expansion in lines 17–31 gives the oriented Pfaffian minors and top Berezin coefficient. At lines 35–39, $X^c=\mathrm{chir}\,\tau(X)\,\mathrm{chir}$ and $\tau(P)=P$ yield the displayed charge-conjugation relation.

Line 50's necessity fails. In the stated draw, pairwise anticommutation is equivalent to vanishing of the symmetric part of $(1-P)^T\bar P N$. For a real counterexample with rational entries, take
$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
P=\begin{pmatrix}I&3J/4\\0&0\end{pmatrix},\qquad
N=\tfrac15\begin{pmatrix}3J&4I\\-4I&-3J\end{pmatrix}.
$$
Direct multiplication gives $P^2=P\ne P^T$, $N^TN=I$, $N^T=-N$, and $(1-P)^TPN=\operatorname{diag}(0,15J/16)$. The last matrix is skew. Under the donor hypothesis $P=P^\dagger=P^2$, pairwise anticommutation holds and the mixed CAR read $(1-P)+N^\dagger\bar PN=1$. This suffices for the intended Fock realization. The donor uses the sufficient hypothesis in `YM/CF/Pastry/Pie.lean:21–32`. For line 60, `YM/CF/Tulip/Tag.lean:49` evaluates $\mathrm{pale}\,A(x)=\mathrm{star}(A(\mathrm{ice}\ x))$, so the reality condition must hold at both configurations. Hermiticity and Safe on the admitted physical `art` still require proof. Strict positivity in line 73 is a positive-mass statement.

## Pfaffian block factorization

`pfaffian_block_factorization.md` · Git blob `f30241e8696ba78170233f2a6876f435afb26a31` · SHA-256 `0e478d006b6d8071c3f55563398982fc2c598362cfaa0aa018603f998ac67e06`.

Lines 23–38 pass. The triangular congruence has determinant one and reversing two even-dimensional blocks has sign $(-1)^{NN'}=1$. Accretive homotopy fixes the orientation of each positive-mass factor. The coarse inverse obeys $D_m'^{-1}=1+sQD_m^{-1}Q^\dagger$.

At line 55 use the limit from positive mass whenever $L_0$ is singular. Normality of $D$ makes $N_0=\ker D\cap\ker Q$ a reducing space for $D$ and $Q^\dagger Q$. On $N_0$, $L_m=m$. On its orthogonal complement $\operatorname{Re}L_0=D^\dagger D+sQ^\dagger Q$ is positive definite in finite dimension. Since $Q$ kills $N_0$,
$$
D'_0=1-sQ(L_0|_{N_0^\perp})^{-1}Q^\dagger,\qquad
\ker D'_0=Q\ker D,\qquad
\dim\ker D'_0=2(r-r').
$$
Indeed, $Dw=0$ with $w\perp N_0$ gives $L_0w=sQ^\dagger Qw$, hence $D'_0Qw=0$. Conversely $D'_0y=0$ gives $w=s(L_0|_{N_0^\perp})^{-1}Q^\dagger y$, $Qw=y$ and $Dw=0$. The polynomial minor formula covers every singular configuration. This agrees with the reduced inverse already present in the blocked-mass companion at line 19. `YM/CF/Paige/Bound.lean:10–39` imposes additional chart, projection and quantitative hypotheses. The finite signed Schur factors establish the displayed physical identities within their stated domains. C15 and the physical fine-block uniform gap remain open on this evidence.

Signed independent AI reviewer: Codex (OpenAI), task agent `/root/donor_audit`, 2026-12-05. The four reviewed mathematical notes were attributed to Claude (Anthropic). No new gate or score is certified here.
