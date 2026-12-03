# Removing rough spatial slices from the complete signed supersymmetry Ward identity

Li Botao with OpenAI Codex. Wilson–Majorana B08/E07. On the signed temporal trace take $N$, $V$, $\beta$, $m=-A/\beta$ and $-1<c<1$ as in [the sparse plaquette theorem][rate]. Take integers $s=o(N^3)$ with $s/[N^3\beta^{-5/2}(1+\log\beta)]\to\infty$. For a spatial slice and one of its three spatial plaquette orientations, sum a fixed smooth function $\psi(q)$ of its original half-traces. Take $0\le\psi\le1$, with $\psi=0$ for $q\ge c$ and $\psi=1$ below a fixed value strictly between $-1$ and $c$. Apply a fixed smooth $0\le h\le1$ to this sum divided by $s$, with $h=1$ on $(-\infty,1]$ and $h=0$ on $[2,\infty)$. Let $G$ be the product of the three resulting factors on the slice and $\Phi$ its product over time. A factor different from one requires at least $s$ faces of one spatial orientation with half-trace at most $c$.

For any fixed product $O$ of the original local gauge-invariant link and ordered gluino polynomials, allow moving centers, polynomially bounded sums and coefficients, and coincident contacts with the [original transfer prescription][words]. Write $\langle\cdot\rangle_m$ for the original normalized signed expectation and $\langle O\rangle_{m,\Phi}=\langle\Phi O\rangle_m/\langle\Phi\rangle_m$. Then

$$
 \limsup_{N\to\infty}\frac{1}{\beta s}
    \log|\langle O\rangle_m-\langle O\rangle_{m,\Phi}|\le -(1-c).
                                                                    \tag{1}
$$

The same upper rate holds for $\langle(Q_\xi\Phi) O\rangle_m$ and $\langle(Q_\eta Q_\xi\Phi) O\rangle_m$. Here $Q_\xi,Q_\eta$ are the two ordered original odd variations with arbitrary independent commuting supersymmetry spinors on the thermal interval, continued through the seam by the fermion sign. The dimensionful conversion to a fixed physical box costs only powers of $N$. This estimate includes the original electric clovers in $O$, even when a varied face and a fermion insertion meet.

## Signed probability on the intermediate charged spaces

A temporal link in a marked word carries a matrix on its open color indices. Across an interval with such indices, $R$ denotes the tensor product of the static representations at their sites, with duals for reversed orientations. Let $T_R$ denote the positive transfer on the invariant gauge–Fock space with these factors, and $Z_R=\operatorname{Tr}T_R^N$. The [charged comparison, equation (36)][words] gives $Z_R^{1/N}\ge e^{-C_O\beta}Z_m^{1/N}$ on the sectors needed by the word. The constants depend on its fixed degree and support radius. For a fixed spatial orientation let $\Pi$ multiply by the indicator of at least $s$ rough faces on one slice, in the spatial representation. The one-slice probability $p_R$ is its expectation in the positive thermal density there. Unitary polar transport identifies it with the corresponding projection in the kinetic representation of $T_R$.

Repeat the same projection at every clock, as in the [one-slice Hölder proof][rate]. In the spatial representation the repeated partition equals the original Euclidean integral with one such indicator at every clock and with the trace of the ordered temporal parallel transports on the static factors. To see the normalization, tensor each one-step kernel with the identity on $R$ and project with $\int\mathcal U(h)\otimes R(h)\,dh$ before closing the color indices. The original spin seam and canonical Fock factors are unchanged. Taking the finite color trace inserts the character of the product of these site rotations. Its absolute value is bounded by $\dim R$. In particular

$$
 p_R^N \le \frac{\dim R}{Z_R}
    \int_{\{\#\mathrm{rough}\ \ge Ns\}} |p_m|e^{-\beta E}dU .
$$

Here the count is in the fixed spatial orientation throughout spacetime. The rate of the integral divided by $Z_m$ is $-(1-c)$ in units $\beta Ns$. The additive error $C_O\beta$ in $\log p_R$ is negligible in units $\beta s$. The sum over the three orientations gives the same one-slice upper rate. The comparison is uniform in source centers under the bounded path hypotheses of equation (36).

## Same-slice insertions and all clocks

In the [exact source step][words] the full ordered relative row matrix $H$ is a spatial multiplication between adjacent sectors $R,R'$ and has norm bounded by $C_O$. Its kinetic representation is $T_R^{1/2}U_R^\dagger H U_{R'}T_{R'}^{1/2}$, where $U_R$ is the unitary polar map to the spatial representation. Split $1-G$ by telescoping its three orientation factors in fixed order. Each term is supported on the bad event for one specified orientation. Write $\Pi_R$ and $\Pi_{R'}$ for this **same orientation** in the two adjacent fibers. The corresponding row factors through $\Pi_R$ on the left and $\Pi_{R'}$ on the right because the event is a scalar multiplication at that slice.

In the Schatten norm of order $2N$ one has the exact identity

$$
 \|T_R^{1/2}U_R^\dagger\Pi_R\|_{2N}^{2N}
   =\operatorname{Tr}\big[(\Pi_R T_{R,\rm sp}\Pi_R)^N\big],
 \qquad T_{R,\rm sp}=U_R T_R U_R^\dagger .
$$

The right side repeats this orientation at every clock, even though the original source row singles out just one clock. Divide it by $Z_R$ and use the static-character bound on the repeated event above. Taking the $2N$th root bounds the relative endpoint factor by $\exp[-(1-c-o(1))\beta s/2]$. Fixing the orientation before this power ensures the spacetime count for that orientation is at least $Ns$. Both ends together gain $\exp[-(1-c-o(1))\beta s]$ on the normalized marked row.

Telescope the original trace and the trace with $G$ at every slice. Each difference has one such row. At the other unmarked clocks the inserted scalar contraction has norm at most one. There are only a bounded number of explicit marked or charged clocks per fixed monomial; their cost after trace Hölder and (36) is at most $C_Oe^{C_O\beta}$. The $N$ choices of the changed slice and all permitted translation sums have logarithms $O(\log N)$. They disappear in units $\beta s$ on the stated family. This proves (1) before division by $\langle\Phi\rangle_m$.

For division by the restricted vacuum the same rate follows directly. In the uncharged spatial representation put $X=T^{1/2}(1-G)T^{1/2}$, where $T$ is the physical transfer. The restricted vacuum is $\operatorname{Tr}(T-X)^N$. It lies between zero and $Z_m$ by ordered eigenvalue comparison. Convexity of $u\mapsto\operatorname{Tr}(T-uX)^N$ on $0\le u\le1$ bounds its drop by the derivative magnitude at zero. Hence

$$
 0\le 1-\langle\Phi\rangle_m
 \le N\frac{\operatorname{Tr}[(1-G)T^N]}{Z_m}
 \le N\exp[-(1-c-o(1))\beta s] .
$$

Convexity follows also by differentiating twice: each summand is the trace of two $X$ factors separated by nonnegative powers of $T-uX$, a squared Hilbert–Schmidt norm. All trace products are finite on the given thermal lattice. The uncut marked expectation costs at most $C_O e^{C_O\beta}$ before polynomial prefactors by [equation (38)][words]. Division now gives (1).

## Global supersymmetry ghosts

In $Q_\xi\Phi$, differentiating $h$ leaves a bounded slice function supported where the relevant rough count is at least $s$. Its other factors are bounded by one. The differentiated sum supplies terms $s^{-1}\psi'(q)Q_\xi q$ indexed by spatial plaquettes. In the [original link variation][ghost] each $Q_\xi q$ is a finite sum of local link–gluino words. The physical ghost profile has at most $O(N^{1/2})$ in lattice units and the polynomial number of summands is allowed in (1). This gives the same two endpoint projections on the differentiated slice, regardless of where the other insertions lie.

At second order, differentiating a second clock creates two supported factors; keep one pair of endpoint projections and bound the other scalar factor in norm. Differentiating the same factor gives $h''$ with two differentiated sums or $h'$ with a twice-differentiated sum. In the latter sum both $\psi''(q)(Q_\eta q)(Q_\xi q)$ and $\psi'(q)Q_\eta Q_\xi q$ have bounded slice coefficients multiplying fixed-degree local words. Use the original Berezin order for each term and its contacts. The identical argument applies with the two variations interchanged. Every term has at least one supported slice and costs at most a polynomial in $N$ beyond the charged trace bound. This proves both stated contact estimates.

In particular the exact integral of $Q_\xi(e^{-S_{\rm total}}\Phi O)$ gives the residual of the restricted full Ward formula as $-\langle(Q_\xi\Phi)O\rangle_m/\langle\Phi\rangle_m$, with the full original action $S_{\rm total}$. The bulk breaking insertion, the relative sign of the uncut Ward columns, and closure of the supersymmetry algebra on physical fields still require separate estimates.

[rate]: rough_face_rate.md
[words]: ../wilson_physical_flux_current/ward_compression.md
[ghost]: susy_cutoff_boundary.md
