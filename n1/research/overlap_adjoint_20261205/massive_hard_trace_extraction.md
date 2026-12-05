# Removing the hard vacuum mass dependence with local trace insertions

Issue #305, adjoint overlap C14/C18. Li Botao (operator), OpenAI Codex (derivation). On $N=32b$ with $b=3^j$, keep the complete positive thermal Majorana Pfaffian, the original block and $s\in\mathrm{spec}(D^*D)$ from [the hard-band estimate](massive_vacuum_bulk.md). There are $12N^4$ eigenvalues with multiplicity. At fixed $M>0$ and $m=M/N\le1$, two explicitly specified traces reproduce the hard part of the massive gauge law with log-density error at most $511^3M^6/N^2$. This estimate also transports the massive normalized terminal words.

### Extraction on the original field space

Use a smooth real function $0\le h\le1$ equal to zero for $s\le1/512$ and one for $s\ge1/256$. For instance in between take the ratio of the original collar bump at $512s-1$ to the sum of that bump and the one at $2-512s$, where the bump at positive $u$ is $\exp(-1/u)$ and is zero elsewhere. Split the field Pfaffian into the positive hard factor
$$
 \exp\!\left[\frac14
 \sum_{\substack{s\in\mathrm{spec}(D^*D)\\\mathrm{with\ multiplicity}}}
 h(s)\log\!\left(1+m^2\frac{1-s}{s}\right)\right]                     \tag{1}
$$
and the original Pfaffian divided by (1). Define every summand with $s\le1/512$ to be zero before dividing by $s$. The remaining factor keeps the full fine vacuum at $m=0$, and at positive mass retains every zero-mode mass factor. The [all-field lower bound](massive_vacuum_bulk.md) also holds for (1) at $m_1=0$, since $h=1$ throughout its proved band.

In (1) replace the logarithm by its first $p\ge1$ Taylor terms at zero in $m^2(1-s)/s$, keeping the remaining Pfaffian factor exact. This constructs a comparison integral on the same gauge links. More generally, multiply **every undivided source coefficient** by the same ratio of the approximate to exact hard factor. This definition applies through vacuum-null fields, including $m=0$. The exact logarithm minus its approximation is a sum of the scalar remainders
$$
 (-1)^p\int_0^y \frac{v^p}{1+v}\,dv,\qquad y=m^2(1-s)/s.
$$
The remainder of the hard log factor thus has one sign on all fields and absolute value bounded by
$$
 \delta=\frac{3N^4}{p+1}(511m^2)^{p+1}.                               \tag{2}
$$
For $p=2$, the two gauge insertions are the sums over all squared singular values of
$$
 \frac{m^2}{4}h(s)\frac{1-s}{s},
 \qquad -\frac{m^4}{8}h(s)\left(\frac{1-s}{s}\right)^2 .
$$
Each is the trace of the corresponding function of the actual $D^*D$. Restoring the exact hard factor to the comparison changes the ratio of the two **normalized** positive gauge densities by a factor in $[e^{-\delta},e^\delta]$ on their common support: their unnormalized correction ranges between one and $e^\delta$, or between $e^{-\delta}$ and one. At $m=M/N$ (2) gives the stated error. It is uniform in $\beta$, including the massless Ward family's choice of the bare coupling.

### Local approximation of each trace

For each fixed integer $l\ge1$, the trace density at a fine site is the spin-colour trace of the diagonal block of $h(D^*D)[(1-D^*D)/(D^*D)]^l$, interpreted as the smooth scalar function just defined, including at zero. It can be evaluated up to $C_{l,q}(1+R)^{-q}$ using only links within lattice distance $R$, for every integer $q\ge1$ with a constant independent of the field, cutoff and site.

Indeed extend the scalar function smoothly to $[-1,2]$ by the same zero and rational formulas beyond the endpoints of $[0,1]$. Expand it in Chebyshev polynomials after the affine change from $[-1,2]$ to $[-1,1]$. Its coefficients decay faster than any inverse power, by repeated integration by parts in the even periodic cosine variable. Use the [hopping truncation](marked_locality.md) of degree label $k$ for $D$. Its Hermitian part approximates $D^*D=\operatorname{Re}D$ with norm error at most $512(1023/1024)^k$ and path range at most $2k+1$. For all sufficiently large $k$ both spectra lie in $[-1,2]$. For selfadjoint contractions $X,Y$ the difference of the $j$th Chebyshev polynomials has norm at most $j^2\|X-Y\|$. Indeed their recurrence gives the first term $U_{j-1}(X)(X-Y)$ and terms $2U_{j-1-i}(X)(X-Y)T_i(Y)$ for $1\le i<j$, where $U$ and $T$ are the second- and first-kind Chebyshev polynomials. The bounds $\|U_d(X)\|\le d+1$ and $\|T_i(Y)\|\le1$ give $j^2$. Therefore replacing the operator in the first $k$ terms costs at most a constant times the hopping error, since the absolute coefficients times $j^2$ are summable. The omitted scalar series costs an arbitrarily high inverse power of $k$. The resulting polynomial has range at most $k(2k+1)$. Choosing $k$ of order $\sqrt R$ (for example $\lfloor\sqrt{R/3}\rfloor$ for $R\ge3$) proves the bound, after multiplying by at most twelve for the on-site trace. The finitely many small radii are covered by the supremum norm. This locality statement concerns the trace insertions in the original integral.

### All terminal rows on one comparison

For $0<m\le1$ the conditional terminal two-row covariance has norm at most $c_b+1/(bm)$ by $\|D_m^{-1}\|\le1/m$, coisometry and the [original noise contact](axial_block_contacts.md). Thus every conditional word of even degree $k$ in rows of norm at most one has modulus at most $(1/2+1/(bm))^{k/2}$: factor out the rows' exterior volume and take the square root of the determinant bound for the compressed skew pairing. Odd readings vanish. Bounded gauge spectators of norm at most one may be inserted. At positive mass the conditional fermion reading is identical in both integrals because the reweighting is scalar on the gauge field. Equation (2) bounds the absolute difference of the normalized readings by
$$
 (e^\delta-1)\left(\tfrac12+\frac{32}{Nm}\right)^{k/2}.               \tag{3}
$$
Thus the same two traces transfer every fixed degree at fixed positive $M=Nm$ with error tending to zero.

For an entire finite list of degrees through $k$, choose one $p\ge2$ with $2p+2\ge k/2$. For $0<Nm\le M$ write $u=Nm$ and $c=3\cdot511^{p+1}/(p+1)$. Since $\delta=cN^{2-2p}u^{2p+2}$, (3) is bounded by
$$
 c\,e^{cM^{2p+2}} N^{2-2p}\,M^{2p+2-k/2}(M/2+32)^{k/2}
$$
for words of degree $k$; use the actual degree in this expression for each subword. At $m=0$ the undivided multiplier is one on every field, so all normalized readings coincide exactly, even in sectors needing zero-mode saturation. The comparison controls the hard vacuum error uniformly down to the Ward root. The soft factor and its interacting source ratios at that root still require the C14 bound.
