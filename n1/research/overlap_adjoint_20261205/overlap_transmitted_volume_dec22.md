# A product estimate for the original reflected overlap inverse

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **f1d2229aea608c31401b9824261b5773cb3241a9**.

## 1. Thermal law and scales

Use [reflected intervals (1)–(4)](overlap_sewing_bands_dec20.md)
**072d973223647b70eebab9f0e8e2cdae333804db** and
[translated tests §§1–2](overlap_sewing_tests_dec20.md)
**2aec064b53d718c7a40178e890027183c4c04fdc**.
Here $D=(1+\Gamma\,\mathrm{sign}(H))/2$ uses the November
Hermitian Wilson kernel $H$ and chirality $\Gamma$. Use the
original smooth gauge product $d\mu_\beta$, periodic gauge and
spatial spin, antiperiodic time, $D_m=m+(1-m)D$, $0\le m\le1$,
$p_m=|\det D_m|^{1/2}$ with the original Majorana orientation,
$Z_m=\int p_m\,d\mu_\beta$ and $d\mathbb P_m=p_m\,d\mu_\beta/Z_m$.
Take $N=32\cdot3^i$, $A=N^3$, $\beta/\log N$ in a fixed compact
positive interval. Expectations allow any translation and time
reflection invariant law $\rho$ of relative entropy
$D(\rho\mid\mathbb P_m)\le A$. Later we average offsets to remove
the invariance. All bounds hold uniformly at large $N$.

Keep the fourth moment scale $u_0=\sqrt{\log\beta/\beta}$, and
change the regularization scale and integer end depth to
$$
 \tau=u_0^{4/7},\qquad d=\lceil\tau^{-4}\rceil,\qquad
 u_0^4=\tau^7,\qquad d u_0^4\le 2\tau^3 .                         \tag{1}
$$
Take a time interval $I$ of $d$ slices. With the scaled end row
$T=\sqrt{1-m}\,T_I$ of [transmission §2](overlap_frequency_transmission_dec20.md)
**8d8fab2287ea551f4f70f6afdbb9ffe609655bde** write
$$
 b=(1+m)\Gamma+(1-m)K_I+\mathrm i TT^\dagger,\qquad
 W_{I,m}=T^\dagger b^{-1}T,\qquad
 \mathcal B=\begin{pmatrix}0&b\\ b^\dagger&0\end{pmatrix},\qquad
 \mathcal T=\operatorname{diag}(T,T).
$$
Here $K_I$ is the first diagonal block of the Wilson sign on
the reflected double. The slice costs are finite almost surely,
hence $b$ is invertible and $\|W_{I,m}\|\le1$ as in reflected
intervals §4. The first and last end selectors on both spectral
components are $P_{\rm left}$ and $P_{\rm right}$. We prove
$$
 \boxed{\displaystyle
 \mathbb E_\rho\#\{\sigma(P_{\rm left}W_{I,m}P_{\rm right})
                          >e^{-c/\tau^3}\}\le C A\tau^3 .}          \tag{2}
$$
The same bound holds in reverse. Singular and eigenvalue counts
include complex multiplicity. We give an intrinsic nonnegative
test for each $I$ so (2) can be used on a common fiber of two
halves. No small-mass norm bound is imposed on $b^{-1}$.

## 2. An inverse after exponential conjugation

Multiply at depth $j=0,\ldots,d-1$ from the left by
$e^{-\alpha j}$, with the same weight on both legs. Write $S$
for this positive diagonal matrix and also its single-leg version.
Take $\alpha=c_0\tau$ with $c_0>0$ sufficiently small and
$h=\alpha(d-1)$. For $B=S\mathcal B S^{-1}$, transmission §2
at both signs of the exponent gives
$$
 \|B-\mathcal B\|\le\tau/2,\qquad
 \|P_{\rm left}T^\dagger S^{-1}\|\le C,\quad
 \|S T P_{\rm right}\|\le C e^{-h}.                                 \tag{3}
$$
In the lower off-diagonal block use the adjoint of the
oppositely conjugated $b$. In particular $h$ lies between
positive constant multiples of $\tau^{-3}$.

Use the rational functions of one variable $x$
$$
 f(x)=\frac{\tau^6}{(x^2+\tau^2)^3},\qquad
 q(x)=\frac{1-f(x)}x
      =\frac{x}{x^2+\tau^2}
       \left(1+\frac{\tau^2}{x^2+\tau^2}
                 +\frac{\tau^4}{(x^2+\tau^2)^2}\right).
$$
The right side defines $q(0)$. For the Schatten norms
$\|\cdot\|_p$ (the $\ell^p$ norms of singular values),
$$
 \|q(B)\|\le C/\tau,\qquad
 \|f(B)\|_1\le C\,\mathrm{Tr} f(\mathcal B).                         \tag{4}
$$
Indeed each resolvent at $\pm\mathrm i\tau$ has operator norm
at most $2/\tau$ and Schatten sixth norm at most twice that
for $\mathcal B$, by factoring out a perturbation of norm at
most $1/2$. Write $B(B^2+\tau^2)^{-1}$ as the mean of the two
resolvents. For the trace norm multiply three of each by
Schatten Hölder, using
$\|(\mathcal B\pm\mathrm i\tau)^{-1}\|_6^6
=\tau^{-6}\mathrm{Tr} f(\mathcal B)$.

Let $E$ be the spectral projection of $\mathcal B$ at
$|x|\le u_0$ and $r=\operatorname{rank}E$. Put
$$
 G=1-f(B)+SES^{-1},\qquad
 J_I=\mathrm{Tr} f(\mathcal B)+
       \sum_{\substack{x\in\operatorname{spec}\mathcal B,\ |x|>u_0\\
                         \mathrm{eigenvalue\ slots}}}
                    -\log(1-f(x))+(1+h)r .
$$
Then $G$ is invertible. The product over all its contracting
singular directions satisfies
$$
       \sum_{\substack{v\in\sigma(G),\ v<1\\\mathrm{singular\ slots}}}
                      \log(1/v)\le C J_I .                           \tag{5}
$$
In fact the eigenvalues of $G$ on the conjugated low space
are $2-f(x)\ge1$. On its invariant complement they are
$1-f(x)>0$. Thus $-\log|\det G|$ is bounded above by the
sum in $J_I$. On the other hand
$\|G\|\le 1+C+e^h$ by the two resolvent bounds. Charge its
first $r$ decreasing singular values at most $C(1+h)r$
in positive logarithms. Subsequent ones are at most the
singular values of $1-f(B)$ displaced by $r$ positions, by
min–max on the kernel of $SES^{-1}$. Their positive log
sum is at most $\|f(B)\|_1$ by the singular-value trace
inequality and $\log v\le v-1$ for $v\ge1$. Subtract the
log determinant to obtain (5). This argument retains the
cost of obliqueness of $SES^{-1}$.

Discard at most $4C J_I/h$ singular directions of $G^{-1}$
to keep norm at most $e^{h/4}$. Since
$$
           B^{-1}=G^{-1}q(B)+G^{-1}SES^{-1}B^{-1},
$$
the second summand has rank at most $r$. Compress the lower
left block $S b^{-1} S^{-1}$ of $B^{-1}$ and use the two end
rows of (3). Outside rank $r+4C J_I/h$ the transmitted matrix
has norm at most $C\tau^{-1}e^{-3h/4}\le e^{-h/2}$.
Changing the orientation gives the reverse estimate with
the same test. Merely counting singular slots of $B$ below
$\tau$ would instead spend order $A d\tau^4$ in rank.

## 3. Cost in the full integral

The input in reflected intervals (2) is
$$
 \mathbb E_\rho\#\{x\in\operatorname{spec}\mathcal B:|x|\le v\}
                 \le C A d(v^4+u_0^4) .                             \tag{6}
$$
Its proof uses the fourth bond moment on the original
interval, preserved under $\rho$ by translated tests §1.
For $\mathrm{Tr} f$ the absolute band through $\tau$ costs
$C A d\tau^4$. On $2^j\tau<|x|\le2^{j+1}\tau$ for $j\ge0$
multiply the count by $2^{-6j}$ and sum. The same estimates
apply to $-\log(1-f)$ above $\tau$ since $f\le1/8$ there.
Below $\tau$, on
$2^{-j-1}\tau<|x|\le2^{-j}\tau$ with upper end above $u_0$,
the logarithm is at most $C(1+j)$ by
$1-f(x)\ge x^2/(x^2+\tau^2)$. The count costs at most
$C A d\,2^{-4j}\tau^4$. Finally
$$
 (1+h)\mathbb E_\rho r\le C\tau^{-3} A d u_0^4\le C A,\qquad
                      \mathbb E_\rho J_I\le C A.
$$
This proves (2) with a deterministic bound $C\tau^3 J_I$
on each interval. The test is measurable, invariant under
changes of gauge and uses only $I$. The determinant argument
still works if the small eigenvalues are arbitrarily close
to zero. The inverse formula itself is used only at finite
slice costs.

## 4. The regularization remainder

With $f_\tau(x)=x/(x^2+\tau^2)+\tau^2 x/(x^2+\tau^2)^2$,
the original response obeys
$$
 \mathcal T^\dagger[\mathcal B^{-1}-f_\tau(\mathcal B)]\mathcal T
       =R+S_1,\qquad
       \mathbb E_\rho(\operatorname{rank} R+\|S_1\|_1)
                                              \le C A\tau^3 .       \tag{7}
$$
Use $E$ for $R$ between the rows. Its rank costs at most
$C A d u_0^4$. On $v<|x|\le2v$, $v\ge u_0$, the scalar error
is bounded by $v^{-1}\min(1,(\tau/v)^4)$. The squared
Hilbert–Schmidt norm of the end rows projected through $2v$
costs $C A(v^4+u_0^4)$ in expectation by reflected intervals
(4), which holds at every length. The sum over doubling
$v$ from $u_0$ through one therefore costs at most
$C A \sum_{\substack{v\ \mathrm{dyadic\ bands}\\u_0\le v\le1}}
\min(v^3,\tau^4/v)\le C A\tau^3$. Above a fixed positive
threshold use $\|\mathcal T\|_{\rm HS}^2\le C A$ and error
$C\tau^4$. The free comparison has the same estimates with
its free count and thermal gap. The functions $f_\tau$ in
(7) and $f$ in (4) have distinct roles.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
