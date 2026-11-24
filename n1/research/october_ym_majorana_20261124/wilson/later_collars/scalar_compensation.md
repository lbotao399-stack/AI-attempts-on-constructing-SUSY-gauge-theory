# The later scalar compensation on rough fields close to a torus-valued connection

Human operator Li Botao. OpenAI Codex, 24 November 2026. Let $S_j$ be the repository's ordered-path covariantization of the repeated free gauge kernel and $S_j^+$ the positive square-root covariantization in the [compact reference theorem (8), (17)](../../../stage40_20261124/reference/positive_compact_reference.md). Set $c=\alpha/722$, where that theorem proves $S_j^+\ge cS_W$ on all real compact fields at every depth. The exact physical gauge input relative to $S_j^+$ contains $(S_j^+-S_j)/g^2$. The estimate below retains this full scalar.

Use $\|\,\cdot\,\|$ for the fundamental operator norm and $\|\,\cdot\,\|_{\rm HS}$ for the matrix Hilbert–Schmidt norm. Suppose that there exists a choice of site frames in which every fine link is within chord $s$ of a link of a common maximal torus, with periodic frame conventions. The corresponding comparison field $\widehat U$ can have arbitrary torus-valued plaquette fluxes, including rough and center plaquettes. This is a condition on the real configuration only. No field or gauge measure is replaced by its torus projection. Let $N_f(U)$ count fine plaquettes where $f_p=-i(U_p-U_p^{-1})$ is nonzero. Uniformly in depth and volume,

$$
\begin{aligned}
 |S_j^+(U)-S_j(U)|
 &\le C s\sum_{\substack{p\\\mathrm{fine\ plaquettes}}}\|f_p\|_{\rm HS},\\
 S_j(U)&\ge \frac c2 S_W(U)-\frac{2C^2s^2}{c}\,N_f(U).
 \tag{1}
\end{aligned}
$$

Here $\sigma_+>0$ and $M_K$ are the previously fixed compact-reference constants. One may take

$$
 C=\frac{\sqrt2}{4}(M_K+c)
 \sum_{\substack{y,z\in\mathbb Z^4\\\mathrm{square\ root\ paths}}}
 [16+8(|y|_1+|z|_1)]e^{-\sigma_+(|y|_1+|z|_1)} .
$$

In (17) the two transports $P_1,P_0$ have common endpoints and respective lengths $\ell_1=|y|_1+|y+t|_1$ and $\ell_0=|t|_1\le\ell_1$. The label $z=y+t$ ranges over all lattice offsets before periodic projection. Unitarity and telescoping give $\|P_i-\widehat P_i\|\le\ell_i s$, $\|f_q(U)-f_q(\widehat U)\|_{\rm HS}\le8\sqrt2s$ and $\|f_q(\widehat U)\|_{\rm HS}\le2\sqrt2$ at the common endpoint plaquette $q$. The two comparison transports have identical action on $f_q(\widehat U)$ since all are torus-valued or in its diagonal matrix algebra. Hence

$$
 \|\operatorname{Ad}_{P_1}f_q(U)-\operatorname{Ad}_{P_0}f_q(U)\|_{\rm HS}
 \le 16\sqrt2\,s+4\sqrt2(\ell_0+\ell_1)s .
$$

Multiplying by $\|f_p(U)\|_{\rm HS}/4$, the exact two square-root coefficients from (17), and summing all ordered paths gives the first inequality in (1). It includes each winding and each prescribed path multiplicity. Write $w=\operatorname{tr}(U_p)/2$ and $S_{W,p}=4(1-w)$. Then $\|f_p\|_{\rm HS}^2=8(1-w^2)\le4 S_{W,p}$. At each nonzero $f_p$,

$$
 Cs\|f_p\|_{\rm HS}\le 2Cs\sqrt{S_{W,p}}
 \le (c/2)S_{W,p}+2C^2s^2/c .
$$

At $f_p=0$ there is no error, even when $U_p=-I$. Combine this with $S_j^+\ge c S_W$ to obtain (1). At $s=0$ one has the exact equality $S_j=S_j^+$, for all torus backgrounds and all fluxes.

## Integrated elementary collar cost on this subfamily

Let the outside fine field be a flat staircase at a flat real coarse connection $V$, with its arbitrary flat holonomies. Extend a collar fluctuation by this same staircase. Assume at most $M$ nonforest output links differ from it. The external dimensionless action and normalized kernel energies at the flat staircase vanish. At most $6M$ fine plaquettes touch a changed link, so $N_f(U)\le6M$. The exact positive averaged-kernel energy is $V_g$ in the original notation. The full compact filling bound applies to all relative links and yields

$$
 \begin{aligned}
 S_j(U)+\sum_{\substack{e\\\mathrm{coarse\ edges}}}V_{g,e}
 &\ge \frac c2\left[S_W(U)+\sum_{\substack{e\\\mathrm{coarse\ edges}}}V_{g,e}\right]
       -12C^2s^2M/c\\
 &\ge\frac{c}{3408}\sum_{\substack{e\\\mathrm{nonforest\ links}}}
          \|U_e-E(V)_e\|^2-12C^2s^2M/c .
 \end{aligned}
 \tag{2}
$$

The second line uses [averaged compact coercivity (13)–(14)](../../../stage40_20261124/compact/averaged_compact_coercivity.md). With $s\le\kappa g$ for fixed $\kappa>0$ and $M\le C_N|\Gamma|$, the entire restored gauge scalar therefore costs at most $\exp[(12C^2\kappa^2/c)C_N|\Gamma|]$ on top of the coercive Gaussian in the input chord metric. This estimate permits large compact excursions along a maximal torus. The restriction to this event is only for a real total-variation upper bound: no characteristic function of its moving boundary is used as a Taylor coefficient. In the original principal Pauli coordinates, the chord is at least $|u_e|/\pi$ on $|u_e|\le2\pi$. The resulting Gaussian for this restricted collar has coefficient $c/(3408\pi^2)$ before rescaling by $g$. All constants are independent of the number of prior reference steps.

Equation (2) controls the exact scalar compensator on a positive-Haar neighborhood of rough reducible configurations at each finite volume; the codimension of those configurations can grow. An estimate of the same kind on rough noncommuting collars and a curved-exterior relative subtraction are still needed for the full later-depth joint gauge logarithm.

## A local cubic estimate for every compact configuration

There is also an unconditional bound in terms of the *actual plaquette defects*, without a chosen torus comparison. For each positive plaquette put $h_p=\|I-\operatorname{Ad}U_p\|_{\rm op}$ in the real adjoint metric. For fundamental eigenvalues $e^{\pm i\theta_p}$,

$$
 h_p=2|\sin\theta_p|,\qquad \|f_p\|_{\rm HS}=\sqrt2\,h_p,\qquad
 h_p^2=4(1-w_p^2)\le2 S_{W,p}.
$$

For each pair of paths in (17) the two routes differ by a loop, contractible on the cover with at most $4(|y|_1+|z|_1)^2$ elementary plaquettes in its filling, including multiplicities. Telescoping the orthogonal **adjoint** transports bounds the operator norm of the difference of the two transports by the sum of $h_r$ over the filling plaquettes $r$. Thus the trace difference, including its factor $1/4$, has modulus bounded by $\tfrac12 h_p h_q\sum_{r\ {\rm in\ filling}} h_r$. Use $3h_p h_q h_r\le h_p^3+h_q^3+h_r^3$. For fixed $y,z$, summing translates and the six orientations charges at most one copy per translate to either endpoint plaquette for each filling occurrence. A prescribed filling plaquette can receive at most six such translated orientation charges for each occurrence. The full factor is at most $(1+1+6)/6=4/3$ times the maximal filling count. Consequently on **every** compact configuration,

$$
 \begin{aligned}
 |S_j^+(U)-S_j(U)|&\le C_3\sum_{\substack{p\\\mathrm{fine\ plaquettes}}}h_p^3,\\
 C_3&=\frac{16}{3}(M_K+c)\!
 \sum_{\substack{y,z\in\mathbb Z^4\\\mathrm{square\ root\ paths}}}
 (|y|_1+|z|_1)^2e^{-\sigma_+(|y|_1+|z|_1)} .
 \tag{3}
 \end{aligned}
$$

The sum over the filling charges is translation covariant on the cover; repeated images on a torus retain their original multiplicities. Equation (3) localizes the error in the scalar bound to actual adjoint curvature, even when a remote defect is arbitrarily large. For $\delta=c/(4C_3)$ it implies

$$
 S_j(U)\ \ge\ \frac c2 S_W(U)-
 C_3\sum_{\substack{p:\, h_p>\delta\\\mathrm{fine\ plaquettes}}}h_p^3 .
 \tag{4}
$$

In particular the original action dominates $cS_W/2$ on the entire adjoint-small plaquette domain, allowing fundamental plaquettes near **either** center element, noncommuting link holonomies and arbitrary volume. On an extended flat collar with $M$ changed fine links, if at most $\kappa g^2 M$ plaquettes have $h_p>\delta$, the term after division by $g^2$ costs at most $8C_3\kappa M$ in the scalar exponent. More generally it suffices that $\sum_{h_p>\delta}h_p^3\le\kappa g^2 M$ with cost $C_3\kappa M$. In both cases (2) holds with the corresponding additive term and unchanged chord coefficient. The remaining uncontrolled part consists of substantial adjoint curvature on a collar without this local mass budget; the earlier torus comparison also controls some of those fields. Equation (3) alone does not absorb all such costs into the compact gauge measure.
