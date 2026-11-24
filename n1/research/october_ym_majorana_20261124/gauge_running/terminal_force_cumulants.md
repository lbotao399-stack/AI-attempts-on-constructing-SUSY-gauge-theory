# Connected forces from terminal gauge links

Human operator Li Botao. OpenAI Codex. In the actual side-three Wilson history denote the prescribed outgoing link by $V_e$, the quaternion mean of its $81$ incoming paths by $M_e$, and $q_e=\operatorname{tr}(V_e^{-1}M_e)/2$. Fix all terminal links outside any selected set. At zero terminal spinor, the complete retained body at depth $j$ has the form

$$
 \rho(V)=\int \exp\!\left(\beta\sum_{e\ {\rm terminal\ links}}q_e\right)\,d\mu,
 \qquad \beta=4/g^2 .
$$

The preceding gauge histories, the earlier transitions, the normalized last Haar denominators, and the [complete pinned Majorana Pfaffian](../wilson/intrinsic/iterated_cycle_body.md) enter $d\mu$, which is independent of every terminal gauge link. The same representation applies with the terminal gluino integrated, to every absolute complementary-minor norm of the finest precision, and to fixed original-source coefficients with their signed minors. The statements below require a nonzero normalization in the indicated probability or signed law. For the physical body positivity of $d\mu$ holds at all depths for nonnegative mass and at the first step on the [signed transfer interval](../wilson/mass_root/one_step_mass.md).

**An exact estimate at any compact exterior.** For the chosen edges let $X$ differentiate along $V_e(t)=V_e\exp(t w_e)$, with $w_e$ an anti-Hermitian traceless matrix of operator norm $|w_e|$. Then $w_e^2=-|w_e|^2 I$. Write $\langle\cdot\rangle_V$ for conditional expectation in the fixed-terminal history, and $Xq=\sum_e Xq_e$. Exact differentiation gives

$$
 X^2\log\rho=-\beta\sum_e |w_e|^2\langle q_e\rangle_V
                 +\beta^2\operatorname{Var}_V(Xq).                  \tag{1}
$$

Here and below each sum over $e$ counts the chosen outgoing edges. Integrate only those terminal links against product Haar probability $dV$, preserving all other terminal links. Integration by parts along their joint one-parameter flow gives

$$
 \int\operatorname{Var}_V(Xq)\,dV
  =\beta^{-1}\sum_e |w_e|^2\int\langle q_e\rangle_V\,dV
  \le\beta^{-1}\sum_e |w_e|^2 .                                     \tag{2}
$$

It follows that the integrated covariance matrix of all real terminal tangents has operator norm at most $1/\beta$ for positive $d\mu$. In fact each off-diagonal edge block vanishes after Haar integration over just one of the two edges: for distinct edges $e,f$, $X_eX_f\log\rho=\beta^2\operatorname{Cov}_V(X_eq_e,X_fq_f)$ and $X_e$ has zero Haar integral. This can coexist with strong pointwise posterior correlations. With the actual physical terminal density, integrate $X^2\rho$ itself. Its zero integral gives

$$
 \int \langle(Xq)^2\rangle_V\frac{\rho(V)\,dV}{\int\rho\,dV}
  =\frac1\beta\sum_e |w_e|^2
        \frac{\int\rho\,\langle q_e\rangle_V\,dV}{\int\rho\,dV}
  \le \frac1\beta\sum_e |w_e|^2 .                                  \tag{3}
$$

Thus (3) bounds the physical mean-square force in every simultaneous direction, uniformly in depth, volume and arbitrarily rough exterior. The inner square uses the actual gauge histories. No Hessian of a chosen compact minimizer enters.

**Several connected forces.** Choose $k\ge1$ distinct outgoing edges and one tangent of norm one on each. Put $T_i=X_i q_{e_i}$ for the corresponding force. At finite volume the coefficient of $t_1\cdots t_k$ in the logarithm of $\langle\exp(\sum_i t_i T_i)\rangle_V$ is their joint cumulant $\kappa_V(T_1,\ldots,T_k)$. In the last exponential only its own $q_{e_i}$ depends on $V_{e_i}$. Consequently $X_1\cdots X_k\log\rho=\beta^k\kappa_V(T_1,\ldots,T_k)$ by differentiation with distinct labels. For a differentiable terminal test $f$ and any choice to integrate edges $1,\ldots,k-1$ in Haar, keeping even $V_{e_k}$ fixed,

$$
 \left|\int f\,\kappa_V(T_1,\ldots,T_k)\,dV\right|
 \le \beta^{1-k}\int|X_1\cdots X_{k-1} f|\,dV .                    \tag{4}
$$

Indeed after those integrations by parts only $X_k\log\rho/\beta=\langle T_k\rangle_V$ remains, and $|T_k|\le1$. For a mixed insertion $O$ independent of the selected terminal links one likewise has
$X_1\cdots X_k\langle O\rangle_V=\beta^k\kappa_V(O,T_1,\ldots,T_k)$.
Integrating all $k$ edges gives an upper bound $\beta^{-k}\sup_V|\langle O\rangle_V|\int|X_1\cdots X_k f|\,dV$. The proof also works for a source coefficient defined only as a complementary minor: differentiate its source-extended finite Berezin integral and use one auxiliary even formal parameter of square zero to select that whole insertion. No division by an individual background Pfaffian is needed.

In any [signed prescribed-terminal window](../wilson/signed_window/physical_terminal_window.md) with $Z_{\rm abs}/Z_m\le R$ uniformly in the selected terminal links, (4) holds for the signed body with the right side multiplied by $R$. The mixed-insertion formula uses the actual normalized coefficient bound (1) of that source theorem. The signed identities (2)–(3) continue to bound the magnitude of the integrated signed quantity by $R\beta^{-1}\sum_e |w_e|^2$. To bound the integral of the *absolute* conditional signed variance, compare the signed conditional law with its normalized absolute law. Their total variation norm difference equals $(Z_{\rm abs}/Z_m)-(Z_m/Z_{\rm abs})$: the positive and negative conditional masses of the absolute law are $(1\pm Z_m/Z_{\rm abs})/2$. Thus their force means differ by at most $(R-R^{-1})\sum_e |w_e|$ and their force covariances by at most $(2+R)(R-R^{-1})(\sum_e|w_e|)^2$. The positive comparison in (2) plus that explicitly supported error controls the integral of the absolute signed variance. On the stated physical logarithmic refinement at fixed terminal resolution the signed error tends to zero faster than any inverse power of the cutoff.

For fixed terminal Wilson tests, derivatives in (4) act on their actual ordered representation matrices. On distinct selected edges each occurring once, a fundamental trace divided by two costs at most one under these unit generators; spectator words may multiply this by their suprema. These are smooth-test estimates after exact integration over the displayed terminal links. A physical next-step kernel whose $k-1$ derivatives grow as $\beta^{k-1}$ can exhaust the gain in (4). Uniform control of such growing tests and the complete local C15 interaction remain open.
