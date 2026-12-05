# Independent review of the directional axial-box estimate

Issue #305. OpenAI Codex, independent transfer review. I accept the conditional massless comparison in `directional_axial_box.md`, Git blob `90511ac5b132d1185770fa199a9c0b58b314f04a`, SHA-256 `1d577e59b5c1404c28fa9716e5e8fd4edcf74c4df973aca718447331f3ab627b`.

1. Put $q=1-p$ in the manuscript's range $1/2\le p\le1$. For the endpoint union projection $P_{\Omega}$, the incoming strong marks give
   $$
   \||D_0|^{-p}R_0(\bar z)P_{\Omega}\|^2
   \le\||D_0|^{-p}R_0(\bar z)P_{\Omega}\|_{\rm HS}^2\le MA^2.
   $$
   For $y=R_0(\bar z)P_{\Omega}v$, spectral Hölder gives $\||D_0|^{-q}y\|\le\||D_0|^{-p}y\|^{q/p}\|y\|^{1-q/p}$. The bare contour resolvent is uniformly bounded. Taking adjoints shows $\|P_{\Omega}R_0(z)|D_0|^{-q}\|\le C_A M^{q/(2p)}$ for $M\ge1$. At $q=0$ this is the bare resolvent estimate, and at $q=p$ it is the union strong estimate itself.

2. Fix an input site of the Wilson stencil. Each of the at most eight incoming hopping blocks has operator norm bounded by twice its link chord. After multiplication by the chirality and the strongly marked reference resolvent, the squared Hilbert–Schmidt norm of that site column is at most eight times the sum of the squares of the individual bounds. Summation over input sites counts each edge at most twice. Thus
   $$
   \||D_0|^{-p}\mathrm{chir}\,R_0(z)\Delta H\|_{\rm HS}^2
     \le64 A^2\sum_e\delta_e^2 .
   $$
   Chirality commutes with $|D_0|$. The exact two-sided resolvent formula inserts $(I+R'\Delta H)P_{\Omega}$ to the right of this marked sum. This factor is uniformly bounded on the real admitted support. Combining with step 1 and integrating gives a relative norm bounded by $C_A M^{q/(2p)}(\sum_e\delta_e^2)^{1/2}$.

3. With all box edges marked, the relative gauge of `relative_axial_box_source_bound.md` has squared-link sum at most $70L^2(E+E_0)$. Its prerequisite $E+E_0\le1/(16L^2)$ follows for $E\le c_A L^{-2-4q/p}$ and $E_0\le c_A L^{-2-4q/p}/4$ upon choosing $c_A\le1/20$. Since $M\le CL^4$, the relative norm in step 2 is at most $C_A L^{1+2q/p}\sqrt{E+E_0}$. A further fixed decrease of $c_A$ bounds this by $1/2$. Any fixed interior edges affected by the gauge are covered.

4. Direct multiplication shows that $|D_0|^{-p}D(V^g)|D_0|^{-q}$ is the reference polar unitary plus the small relative perturbation. To invert, place $|D_0|^{-q}$ on the left of the middle inverse and $|D_0|^{-p}$ on its right. Every outgoing terminal column lies in the cut-tree subspace. The two compressed powers cost $(AN^p)^{q/p}$ and $AN^p$, yielding $2A^{1+q/p}N$ after multiplication. On the $r$ terminal rows, $|\det(I+tQ_bD(V^g)^{-1}Q_b^*)|\le (1+2A^{1+q/p}Nt)^r$. Taking its square root and multiplying by $c_b^{r/2}$ gives exactly $(c_b+64 A^{1+q/p})^{r/2}$ since $c_bNt=32$.

5. The high-energy comparison follows from the earlier directional first-moment theorem. Spectral interpolation gives the first endpoint moment from the order $2p$ bound, using the uniform bound of the bare resolvent and the fixed rank of every endpoint pair. The half-inverse on the terminal subspace has norm at most $(AN^p)^{1/(2p)}$. Both the real arbitrary-filling upper determinant bound and the complex-ray vacuum lower integral apply with a cutoff-independent constant. This uses the raw link cubes on the true integration mask.

6. Write $k=2+4q/p$. Dividing the positive entropy and Wilson variation by the high-energy scale $\beta/L^k$ gives bounds $C_{A,r}(L^k+L^{k+4}\log\beta)/\beta$ and $C_A L^{(k+4)/2}/\sqrt\beta$. Both vanish under $L^{k+4}\log\beta=o(\beta)$. The width exponents at $p=1/2$ and $p=1$ are respectively $10$ and $6$. The existence of enough qualifying exteriors in the complete terminal measure is an additional hypothesis.
