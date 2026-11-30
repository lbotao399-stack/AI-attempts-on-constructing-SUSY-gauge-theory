# Necessary bare mass displacement for a finite-energy odd state

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Use the unrestricted physical thermal measure, $g_N^2=K/\log N$, $\beta=4/g_N^2$, and the compatible October mesobox refinements of the [negative-mass theorem](subpole_winding.md) and [nonnegative-mass theorem (8)](../reviews/massive_maxwell_decay.md). In particular the physical period is divisible by three and the box side lies in $[\sqrt\beta,2\sqrt\beta]$ with an even number of boxes along each axis. Write $\Lambda_+$ and $\Lambda_-$ for the leading physical-transfer eigenvalues in even and odd fermion parity. The stiffness-unit one-loop coefficient $b_{\rm pole}=4c_W$ has the strict cluster enclosure $6514278/10^7<c_W<6514296/10^7$. [Coefficient and source conventions](one_loop_mass.md)

The **entire interval** between the two running masses used in the period-36 and period-45 experiments obeys
$$
 \liminf_N\ \inf_{|m|\le12/(25\beta)}
     \beta\log\frac{\Lambda_+(N,m)}{\Lambda_-(N,m)}
 \ \ge\ b_{\rm pole}-\frac{12}{25}
 \ >\frac{21257112}{10^7}.
$$
For nonpositive masses use the signed theorem with $b=12/25$, which subtracts $\beta m$ from the gap. For nonnegative masses, theorem (8) subtracts $\beta\log(1+m)\ge0$. Any near-minimizing sequence has a subsequence of one of these two signs, giving the uniform infimum bound. The fixed-coefficient statements can be applied to subsequences by extending the mass assignment by zero at other allowed cutoffs. In particular the upper endpoint itself has lower limit greater than $30857112/10^7$.

In a box of fixed physical side, each interval of fixed positive physical time uses a number of transfer steps of order $N$. For a unit odd vector, the norm after $\lfloor uN\rfloor$ steps normalized by the even vacuum eigenvalue is bounded by $(\Lambda_-/\Lambda_+)^{\lfloor uN\rfloor}$ for each fixed $u>0$. The bound just proved makes this go to zero uniformly throughout the test interval. Equivalently the bottom odd energy in inverse box units, $N\log(\Lambda_+/\Lambda_-)$, tends to positive infinity. A root of the finite Ward numerator inside this running interval would still have that property.

More generally, suppose $m_N\to0$ on these refinements and the odd sector contains an excitation of bounded physical energy above the even vacuum throughout the sequence. Then necessarily
$$
 \limsup_N \beta m_N\le-b_{\rm pole},\qquad
 \limsup_N\frac{m_N}{g_N^2}\le-c_W<-\frac{6514278}{10^7}.
$$
Otherwise there is an $\epsilon\in(0,b_{\rm pole})$ and an infinite subsequence with $\beta m_N\ge-b_{\rm pole}+\epsilon$. If $m_N\le0$ on a further subsequence, the signed theorem with $b=b_{\rm pole}-\epsilon$ gives $\liminf\beta\log(\Lambda_+/\Lambda_-)\ge\epsilon$. If $m_N\ge0$ on a further subsequence, theorem (8) bounds the same lower limit by $b_{\rm pole}$ from below. In either case $N/\beta\to\infty$ contradicts bounded odd energy. This supplies a one-sided necessary condition. The mass giving an admissible Ward zero and the behavior at or beyond this boundary are open.

There is also a bound on the original mixed Ward products throughout the tested interval. At $t=N/3$ write $P$ for the raw numerator, $\widehat\delta$ for the fitting determinant, and $Z_N$ for the signed vacuum. Then
$$
 \limsup_N\frac{\beta}{N}
 \log\sup_{|m|\le12/(25\beta)}
     \frac{|P|+|\widehat\delta|}{Z_N^2}
 \ \le -\frac23\left(b_{\rm pole}-\frac{12}{25}\right).
$$
For nonpositive masses, the signed two-gluino estimate at each of $t,t\pm1$ bounds each original row by a polynomial in $N$ times $e^{-c(t-1)/\beta}$ for every $c<b_{\rm pole}-12/25$. The bounded clovers, spatial source sum and the centered difference only cost polynomial factors. On the nonnegative side use the positive spin matrices in (8), their Cauchy–Schwarz bounds on electric–magnetic entries and the original centered spin identities. The exponential is bounded by $\exp[-(t-1)\log(1+b/\beta)]$ for every fixed $b<b_{\rm pole}$, with polynomial prefactor. Multiply the separately averaged rows of the two histories. Since $\beta\log N/N\to0$, all these polynomial factors drop out of the stated logarithmic bound. Thus any polynomial rescaling of the vacuum-normalized fitting determinant vanishes on this interval. A quotient of the two products still depends on their relative size and signs. [Exact physical spin identities](positive_mass_spin_order.md)

[Independent normalization, mass and orbit checks](../reviews/running_mass_exclusion_scope.md)
