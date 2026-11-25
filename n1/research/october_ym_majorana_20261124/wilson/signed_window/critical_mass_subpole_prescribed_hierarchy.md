# Prescribed Wilson terminal fields and the complete source hierarchy below the one-loop coefficient

For Li Botao, OpenAI Codex. Use the original side-three block with fine side $N$, terminal volume $V_j=(N/3^j)^4$ after $j\ge1$ steps, and all its normalized gauge transitions. On the regular even mesobox refinements of [the signed Wilson estimate](critical_mass_subpole_signed_chessboard.md), fix $0<b<b_{\rm pole}$, $-b/\beta\le m\le0$, $\beta=4\log N/K$ and $K>0$. There exists $c_*>0$ such that the following holds for $V_j\le c_*\beta$. Prescribe any real terminal link field $V_{\rm term}$. Keep the integrated terminal gluino ($p=0$) or pin it to zero with its exact $p=2/(3^j-1)$. Denote the original conditional signed vacuum and undivided fine comasses by $Z_m(V_{\rm term})$ and $F_{j,k}$ in the [canonical terminal normalization](physical_terminal_window.md). For constants $c,C>0$ independent of the terminal links, the blocking histories, $j$ and $k$,

$$
 Z_m(V_{\rm term})>0,\qquad
 1\le\frac{\displaystyle\int\max_{0\le k\le6N^4}(c/\beta)^k
                  F_{j,k}\,d\mu_{V_{\rm term}}}{Z_m(V_{\rm term})}
      \le1+C e^{-c\beta^2}.
 \tag{1}
$$

The same normalized numerator on the exceptional set of the fine signed estimate alone is at most $C e^{-c\beta^2}$. The bound includes all original saturated sources. The pin is a perturbation of a gapped matrix on the good set; its covariance need not be accretive before applying the pin.

**Good and exceptional pinned weights.** Choose the source amplitude $h=c_b/\beta>0$ sufficiently small that the preceding fine theorem gives $\|D_m^{-1}\|\le h^{-1}$ and $P_m>0$ on its good event $G$, and

$$
 \int_{G^c}\max_{k} h^k F_k\,d\mu
       \le\varepsilon Z_m,\qquad \varepsilon\le C_b e^{-c_b'\beta^2}.
$$

Here $d\mu$ contains the ordinary fine Wilson Haar weight and $Z_m$ is the unconditioned thermal fine vacuum. In particular the positive good fine vacuum integral is at least $(1-\varepsilon)Z_m$. For the physical forest coisometry $Q_{(j)}$ put $D_p=D_m+pQ_{(j)}^\dagger Q_{(j)}$. Since $3^j=N/V_j^{1/4}$ one has $p/h\le C_b\beta V_j^{1/4}/N=o(1)$ throughout the stated terminal range. On $G$ the determinant lemma and continuation from zero pin strength imply

$$
 P_p\ge (1-p/h)^{6V_j}P_m>0,\qquad
             \|D_p^{-1}\|\le (h-p)^{-1}.
$$

Indeed the $12V_j$-dimensional matrix $I+pQ_{(j)}D_m^{-1}Q_{(j)}^\dagger$ has smallest singular value at least $1-p/h$. The original Pfaffian has the positive real orientation along the entire pin interval by the same bound. For $h'=h/2$, every good history therefore satisfies $\max_k(h')^k F_{j,k}=P_p$ at large $N$.

On any history, the exact pin Berezin expansion in its $6V_j$ unit skew pairs gives $F_{j,k}\le\sum_i{6V_j\choose i}p^i F_{k+i}$ with out-of-range tensors zero. Consequently

$$
     \max_k(h')^k F_{j,k}\le (1+p/h)^{6V_j}\max_q h^qF_q.
$$

This includes singular fibers and a field-dependent $Q_{(j)}$ before any gauge integration. Each of the $4V_j$ final normalized gauge kernels lies between $e^{-\beta}/Z(\beta)$ and $e^{\beta}/Z(\beta)$ as in the terminal estimate. Upon removing those final factors at their endpoints, the earlier normalized transitions integrate to one for every remaining function of the fine links alone. The common scalar pin normalization is restored identically in both integrals. Thus, relative to the positive conditional good pinned vacuum, the exceptional maximum costs at most

$$
 \delta=\frac{\varepsilon}{1-\varepsilon}\,
        e^{8\beta V_j}
        \left(\frac{1+p/h}{1-p/h}\right)^{6V_j}.
$$

Choose $c_*$ so that $8c_*<c_b'/2$. The remaining logarithm beyond $8\beta V_j$ is $O(V_jp/h)=o(1)$ uniformly for $V_j\le c_*\beta$. Hence $\delta\le C e^{-c\beta^2}$. The true conditional signed vacuum is at least $1-\delta$ times the good vacuum; the conditional maximum integral is at most $1+\delta$ times it. This proves (1).

**Physical source coefficients.** The [complete original Berezin source norm](physical_contact_norm.md) applies using $h'$ in its row weights and $(1+\delta)/(1-\delta)$ as the comass ratio. For $n=3^j$, $c_j=(1-n^{-1})/2$, terminal radius $H$, and original rows of norms bounded by $u_i$ and radii $r_i$, put

$$
 X=(h')^{-1/2}\left[\sum_{i\;\mathrm{original\ rows}}r_i u_i
                   +\frac{12V_j H}{\sqrt n\,c_j}\right].
$$

After extracting the explicit terminal Gaussian contact and normalizing the vacuum to one, the positive-degree coefficient sum of the remaining source series is at most $u=(1+\delta)(\cosh X-1)/(1-\delta)$, and the absolute source logarithm at most $-\log(1-u)$ when $u<1$. These follow by summing the ordered exterior coefficients with all terminal and original rows and their product radii. For fixed $H$, a fixed number of physical original rows bounded away from zero resolution (their squared norms are $O(N^{-1})$), and bounded radii, $X^2\le C\beta(1+V_j^{9/4})/N$. Even if the full terminal lattice is assigned as support, multiplying by $e^{a_*V_j}$ preserves convergence to zero at any fixed $a_*>0$ whenever $V_j=o(\beta)$, or for $V_j\le c_*\beta$ with the additional strict inequality $a_*c_*<K/4$. Fixed-order real terminal derivatives for terminal-independent row maps cost only powers of $(1+\beta)(1+V_j)$ by the same normalized-kernel quotient rule.

Compatibility of the two grids is necessary for this proof. For example each fixed **even** terminal side $n_0$ admits a cofinal physical refinement. Choose $L=3^h$, $j=\lfloor K9^h/(8\log 3)\rfloor$, $N=n_0 3^j$. Then $\beta=9^h/2+O_{K,n_0}(1)$, so $\sqrt\beta\le L\le2\sqrt\beta$ eventually and $N/L=n_0 3^{j-h}$ is even. Fine tori ending on a fixed odd terminal side through side-three blocking are odd and fall outside this even-tiling input. Equation (1) concerns strict subpole masses on compatible physical grids. The signed hierarchy at a propagating Ward mass remains open.
