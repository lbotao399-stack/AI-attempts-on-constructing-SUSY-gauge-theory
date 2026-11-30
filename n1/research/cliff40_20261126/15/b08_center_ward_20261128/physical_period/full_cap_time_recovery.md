# Relative recovery of each physical spin matrix on the entire mass cap

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation, input `ac35529`. Take $t=N/3$, $g^2=K/\log N$ for fixed $K>0$, $|m|\le1/2592$, and spatial momentum zero. All matrices are vacuum-normalized. There are constants $c,\eta>0$, independent of $N$ and $m$, for which measurements at disjoint lags through $(1-\eta)t+O(1)$ reconstruct each of the two projected electric–magnetic Gram matrices at $t,t\pm1$ to relative quadratic-form error $O(e^{-cN})$. The same polynomial applied to each original scalar row reconstructs both independent-history products. In the notation of the original spin identity their common absolute error is bounded by
$$
 C e^{-cN} Z_N^2\,c_2(t)^{3/2}
 \sqrt{\operatorname{tr}G_+(t)+\operatorname{tr}G_-(t)} .
 \tag{1}
$$
Here $Z_N$ is the signed vacuum and $c_2=p_++p_-$ is the original full-current spin sum. A sign follows if its reconstructed magnitude exceeds this error and the input uncertainty.

**A polynomial with a relative remainder.** Fix a disjoint starting lag $\ell$ whose centered neighbors are disjoint and set $n=t-\ell$. Let $R$ be the transfer eigenvalue ratio multiplying each transition on advancing a single time step, including the reverse thermal orientation. Take the common $A>1$ from the [physical fixed-band bound and its spin-projected version](../reviews/full_current_fixed_band_scope.md). Set $q=1/(8A^3)$, $B=2A^2$, and $k=\lfloor nq/(2B)\rfloor$, which is positive eventually. For $y\ge0$ use the polynomial of degree $n-k$
$$
 \sum_{\substack{k\le j\le n\\\mathrm{binomial\ orders}}}\binom nj q^j(y-q)^{n-j}
 =\sum_{\substack{0\le h\le n-k\\\mathrm{measured\ lags}}}
 (-1)^{n-k-h}\binom nh\binom{n-h-1}{k-1}q^{n-h}y^h .
 \tag{2}
$$
Expanding the powers and using the alternating partial binomial sum proves the identity. The sum of absolute coefficients is at most $(1+2q)^n$ by expanding the left side with absolute values.

For $q\le y\le B$, divide the left side by $y^n$. The missing part is the probability of fewer than $k$ successes in $n$ independent trials of success probability $q/y$. Markov's inequality applied to $2^{-X}$ for their count $X$ bounds this probability by
$$
 2^k(1-q/(2y))^n\le e^{-nq/(8B)} .
$$
For $y>B$ the same probability is at most one. For $0\le y<q$, taking absolute values on the left of (2) gives at most $(q+|y-q|)^n$, so its error against $y^n$ is at most $2(2q)^n$.

For any complex unit direction and either spin, integrate (2) at $y=R$ against its positive transfer measure at $\ell+i$, where $i=0,\pm1$. The [full two-order norm bound](../reviews/full_cap_current_columns.md) gives total mass at that lag at most $C g^2$. For $R>B$ the mass of the target moment at $u=t+i$ is at most $C g^2 B^{-(N-u)}$, since its multiplier against the two-order weight is $R^u/(1+R^N)$. At every target $u$ the same quadratic form is at least $c g^2 A^{-(N-u)}$ by the unsymmetrized spin bound. Thus after division by its own target value, the low and high tails cost at most
$$
 C(2q)^n A^{2t+1}+C(A/B)^{2t-1}.
$$
Both decay exponentially in $N$. The middle-interval error is bounded by $e^{-nq/(8B)}$ times the same target. This proves the stated matrix inequality in every direction, with $\eta=q/(2B)$. The small perturbation to a matrix need not have a fixed sign.

**Ward products.** The same moment bound at $t$, splitting at $|\log R|=3\log(2A)$, gives $G_\sigma(t+i)\le C G_\sigma(t)$ in the order of Hermitian matrices. On the retained band the shift costs a fixed factor; on its complement the absolute cost in each unit direction is at most $C g^2(2A)^{-3(t-1)}$, absorbed by its target floor. Polarizing the relative matrix error bounds the error of the real electric-versus-full mixed entry at each shifted time by
$$
 C e^{-cN}\sqrt{G_{\sigma,EE}(t)\,p_\sigma(t)} .
$$
The original row $\tau_1+\sigma\tau_2$ is twice the centered difference of this entry. The size of each $\tau_i$ is therefore at most $C\sqrt{c_2(\operatorname{tr}G_++\operatorname{tr}G_-)}$ and its reconstruction error has the extra factor $e^{-cN}$. The original $c_i$ and $\partial c_i$ have size at most $Cc_2$ and error at most $Ce^{-cN}c_2$. Insert $s_1+2\tau_1=\partial c_2$, $s_2+2\tau_2=\partial c_1$ in the numerator before telescoping. These identities still hold after the common linear reconstruction. The two products are
$$
 P/Z_N^2=(\partial c_1)\tau_1-(\partial c_2)\tau_2,\qquad
 \widehat\delta/Z_N^2=c_1\tau_2-c_2\tau_1 .
$$
This proves (1). Finite input intervals propagate through the coefficients of (2), with common row-error amplification at most $(1+2q)^n$. The proof supplies existence of the uniform constants; using it as a numeric certificate also requires validated values for the physical band margin and envelopes. [Exact polynomial and thermal replay](replay_full_cap_time.py)

## Identical early data and opposite later signs

The following two positive thermal spectral fixtures identify information missing from early full-cap measurements. Fix any $\epsilon>0$ and measure all six original rows at any selected times at most $(1/3-\epsilon)N$. Let $M$ count the distinct lags including their two centered neighbors, and suppose $1\le M=o(N)$. There are two positive spin-resolved spectra in the *same* fixed energy band with exactly identical measured rows, opposite target numerators, and the same strictly positive target determinant. The target ambiguity divided by $c_2(t)^2$ has logarithm $o(N)$. If $M=o(N/\log N)$ its lower limit is strictly positive. These are tests of the spectral hypotheses, with no assignment to a particular Wilson gauge law.

Set $q=2M/(2M+1)$ for this calculation. Form the monic polynomial with roots $q^l,q^{N-l}$ for each measured lag $l$, writing its coefficients as $a_j$ in ascending powers. Give atom $R_j=q^j/2$ the two diagonal weights $|a_j|\pm\sigma a_j/2$ in spin $\sigma$, with opposite choices on the electric and magnetic diagonals. The second fixture swaps these two choices. Advance weights by $R_j^u$ on the forward arc and add the opposite-spin weights with $R_j^{N-u}$ on the reverse arc. All weights are positive, and $1/8<R_j\le1/2$ since $(1+1/(2M))^{2M}<e<4$. A common positive rescaling to finite total mass is allowed. The same matrices can be realized by direct sums of two-state thermal transitions with these ratios and suitable matrix elements.

For the forward signed and absolute sums $H(u)=\sum_j a_jR_j^u$ and $U(u)=\sum_j|a_j|R_j^u$, all measured $H(l)$ and $H(N-l)$ vanish. The full spin norm is the same $p=2[U(u)+U(N-u)]$ in both projections and both fixtures. The electric-minus-magnetic diagonal differences are $\pm\sigma[H(u)-H(N-u)]$. Thus $\widehat\delta/Z^2=-2p\,\partial p>0$ at $t$, while the two $P/Z^2$ are equal and opposite with magnitude $2|\partial p|\,|\partial[H(t)-H(N-t)]|$. The derivative acts on the lag $u$ in $H(u)-H(N-u)$.

The exact ambiguity factor is
$$
 \frac{|H(t)|}{U(t)}
 =\prod_{\substack{l\ \mathrm{measured\ lags}\\v\in\{l,N-l\}}}
      \frac{|q^t-q^v|}{q^t+q^v}.
$$
Every factor is at least $(1-q^{\epsilon N/2})/(1+q^{\epsilon N/2})$ for large $N$. Since $-\log q\ge1/(2M+1)$, the logarithmic loss is $O(M e^{-\epsilon N/(4M+2)})=o(N)$, and it vanishes if $M=o(N/\log N)$.

To check the centered derivatives, in the interval $[t-1,t+1]$ the logarithmic derivative of $|H(u)|$ is
$$
 -\log 2+(\log q)\sum_{\substack{l\ \mathrm{measured\ lags}\\v\in\{l,N-l\}}}
                 \frac{q^u}{q^u-q^v}
 =-\log2+M\log q+o(1).
$$
Terms from early roots have magnitude $O(q^{\epsilon N/2})$ and those from late roots differ from one by that amount. Also $M|\log q|\le1/2$. The root pairs give exactly $H(N-u)=(q^M/2)^{N-2u}H(u)$ and the same reflection factor for $U$. Its value and derivative are exponentially small at the target. The forward $U$ has every one-step ratio between $1/8$ and $1/2$. Consequently $|\partial p|/p$ and $|\partial[H(u)-H(N-u)]|/|H(t)|$ at $t$ are bounded above and below by positive constants. This proves the scaled ambiguity assertions. The [three rational fixtures](replay_full_cap_time.py) also verify all six scalar rows directly before multiplying them.

For $M=o(N/\log N)$ the [independent derivative calculation](../reviews/full_cap_time_recovery_scope.md) gives a lower limit of $4/9$ for each $|P|/(Z_N^2c_2^2)$ and $8/9$ for the difference between the two spectra in these units.
