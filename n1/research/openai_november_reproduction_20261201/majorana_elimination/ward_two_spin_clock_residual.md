# A four-column test for the original Ward residual

Wilson–Majorana B08.3.3. Use the [same normalized transfer measure](ward_electric_short_clock_margin.md) at $t=N/3$, with $q=e^{-E}$, $n=N-2t$, $y=q^n$, $f=(q^{-1}-q)/2$. In the basis $(w,e)$ of the full and electric sources let $G_\pm(s)$ be the real current matrices at a separated clock $s$. Define $u=-\partial p_+$ and $v=\partial p_-$ from the centered full-source readings. With $a=\tau_1-\tau_2$ and $b=-(\tau_1+\tau_2)$,
$$
 \frac{P}{Z_m^2}=-au+bv,\qquad D=u-v=\int (1-q^n)f\,dM_{ww}\ge0.
$$
Every consecutive pair of powers $q^{r-1},q^r$ in the geometric sum for $1-q^n$ gives $D\ge2\int q^r f^2dM_{ww}$. Take $1\le r<n$ with $t-r,t+r,t-n+r$ all separated on the circle. Form the measured matrix
$$
 \mathcal G_r=\begin{pmatrix}
 G_+(t-r)&G_-(t+r)\\ G_-(t+r)&G_-(t-n+r)
 \end{pmatrix},\qquad
 z=(u,b/2,v,a/2)^{\mathsf T}.
$$
Its four columns are the sources $q^{-r/2}(w,e)$ and $q^{n-r/2}(w,e)$ in the transfer inner product. The three blocks have weights $q^{-r},q^{n-r},q^{2n-r}$. Pair each column with $q^{r/2}fw$. This gives $z$, so $z$ belongs to the range of $\mathcal G_r$ including when this matrix is singular. For any real column $\xi$,
$$
 |\xi^{\mathsf T}z|^2\le(\xi^{\mathsf T}\mathcal G_r\xi)\int q^r f^2 dM_{ww}.
$$

Let $H_\pm=p_\pm(t-1)$ be the two earlier full-source norms, and take $n\ge4$. The first and last pairs of powers are disjoint. Cauchy–Schwarz on $w$ gives $D\ge 2(u^2/H_++v^2/H_-)$ when $H_\pm>0$. Also $(u-v)^2\le(H_++H_-)(u^2/H_++v^2/H_-)$. Hence $D\le(H_++H_-)/2$. If an earlier full norm vanishes then positivity and $q>0$ give zero full-source measure and $P=0$.

Take $\xi=(-a,x,b,y')^{\mathsf T}$ for any real coefficients $x,y'$. The original signed numerator, on the same mass and coupling as the measured matrices, satisfies
$$
 \boxed{\displaystyle
 \left|\frac{P}{Z_m^2}+\frac{bx+ay'}2\right|
 \le \frac12\sqrt{(H_++H_-)\,\xi^{\mathsf T}\mathcal G_r\xi}.}
$$
In particular set $x=as$, $y'=-bs$ for any real $s$. Put
$$
 L_r=a^2G_+(t-r)-2abG_-(t+r)+b^2G_-(t-n+r).
$$
The integrand of $L_r$ has the nonnegative weight $q^{-r}(bq^n-a)^2$. If $e^{\mathsf T}L_re>0$, minimizing the bound in $s$ yields
$$
 4\left(\frac{P}{Z_m^2}\right)^2\le(H_++H_-)
 \left[w^{\mathsf T}L_rw-\frac{(w^{\mathsf T}L_re)^2}{e^{\mathsf T}L_re}\right].
$$
When the electric diagonal vanishes, its mixed entry vanishes and the bracket is $w^{\mathsf T}L_rw$. At a regular mass divide the square root by $2|\widehat\delta/Z_m^2|$ to bound $|P/\widehat\delta|$. This gives an explicit sufficient estimate for a controlled residual on the original construction trajectory, with no sign hypothesis on $a,b$.

At $n=12$, take the two atoms $q=1/2,3/2$ in $dM$ with weights $1,1/4$ and $(w,e)$ coordinates $(1,1),(1,1/2)$. For $r=3$ both diagonal blocks are positive definite while $\mathcal G_3$ has rank two. Its range is spanned by $(1,1,q^{12},q^{12})$ at $q=1/2$ and $(1,1/2,q^{12},q^{12}/2)$ at $q=3/2$. The two electric entries already fix the coefficients in this basis. Direct substitution gives
$$
 (u,v,a,b)=\left(\frac{31}{48},-\frac{885723}{65536},
 -\frac{885711}{65536},\frac{67}{48}\right),\qquad
 \frac{P}{Z_m^2}=-\frac{166075}{16384}.
$$
At $x=-885687/65536$, $y'=-139/48$ the four-column test gives this value with zero uncertainty. Both earlier single-spin blocks have rank two and leave their individual full slopes undetermined by the corresponding range condition. [Exact arithmetic](check_ward_two_spin_clock_residual.py)

Human operator Li Botao. OpenAI Codex calculation. Internal OpenAI Codex reviewer `transfer_review` independently checked the time reflection, the disjoint pairs, the squared-norm bound and the exact example.
