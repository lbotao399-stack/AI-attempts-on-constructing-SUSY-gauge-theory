# Uniform remainder through the bump radius

Independent addendum to the review of `gauge_weight_analyticity.md` at PR #334, commit `b644bdf9a1cd50a1fce544d0677f03ab09702950`, line 58. The larger-interval bound has now been certified.

Let $t=2\arcsin(1/480)$ be the radius $\theta_0$ of the single bump. With the note's radial profile $F$, set $Y(v)=t^{-1}\sin(tv)F(tv)$ on $[0,1]$, $J=\int_0^1Y(v)^2\,dv$ and $A=\kappa t^2$. For $0<z\le1$ the angular Haar integral is
$$
w(z)=\frac{W(tz)}{W(0)}=
\frac{t}{2J\sin(tz)}
\int_0^1Y(v)\int_{|v-z|}^{\min(1,v+z)}Y(u)\,du\,dv .
$$
Indeed, for a fixed polar angle $tv$ the relative polar angle $tu$ satisfies $\cos(tu)=\cos(tv)\cos(tz)+\sin(tv)\sin(tz)\cos\varphi$, where $\cos\varphi$ has uniform probability on $[-1,1]$. The differential is $t\sin(tu)\,du/[2\sin(tv)\sin(tz)]$. Normalization by the identity value cancels the radial Haar constant.

The C++ witness uses $N=2^{17}$ radial cells and $z=j/512$, $32\le j\le512$. On each radial cell $[i/N,(i+1)/N]$, $\sin(tv)/t$ increases and $F(tv)$ decreases. Directed endpoint products enclose $Y$ between integers times $2^{-24}$. Squares of these bounds enclose $N J$ after the common integer rescaling. Let $k=Nz$. On cell $i$ the extreme lower limits $N|v-z|$ are the smaller and larger of $|i-k|,|i+1-k|$. The extreme upper limits are $\min(N,i+k)$ and $\min(N,i+1+k)$. Summing cell integrals on the common inner interval gives the lower bound, and summing on their union gives the upper bound. All sums and products before the final interval divisions use exact unsigned integers. Each inner prefix is at most $2^{41}$, each full numerator at most $2^{82}$ and each norm numerator at most $2^{65}$. The binary64/100-bit MPFR end calculations use outward rounding.

With $R(tz)=\log w(z)+A(2\sin(tz/2)/t)^2$ and $A$ from `donor334-2mom.cpp`, the replay returns
```
N=131072 m=512 min_W=0x1.3e08a46dc87cap-3 min_R=-0x1.aa2787818fd81p-14 max_R=0x1.8299eb5c9b969p-3 node=503
```
Thus $w>0.155$ and $-0.000102<R<0.188771$ at every node. The positive character expansion gives $w(z)=\mathbb E\cos(Ktz)$ and $\mathbb E(Kt)^2=2A$, so $|w'|\le\sqrt{2A}<3$, $|w''|\le2A$. Every point on $[1/16,1]$ has distance at most $1/1024$ from a tested node, giving $w>1/8$. Two derivatives of $R$ therefore satisfy
$$
\left|\frac{d^2R(tz)}{dz^2}\right|
\le \frac{2A}{w}+\frac{2A}{w^2}+2A
<302 .
$$
Linear interpolation between nodes has error at most $302/(8\cdot512^2)$. This proves $|R(tz)|<0.189$ on $[1/16,1]$. On $0\le z\le1/16$ the two-moment proof gives $|R(tz)|\le(13/5)z^4<0.189$. Consequently line 58's larger-interval bound $0.19$ holds, jointly with the corrected subradius bound $(13/5)z^4$.

Witness `donor334-full-gauge.cpp`, SHA-256 `ee0f19ec7d1dac43850e994d895f32d34d5608e395c5fdd7f2f4101a97f66032`. Build with C++17, binary64, contraction disabled, MPFR and GMP as in the four-note review. This is a real small-field pointwise estimate. Real derivative budgets for the renormalization step and the large-field complement are open.

Signed independent AI reviewer: Codex (OpenAI), task agent `/root/donor_audit`, 2026-12-05.
