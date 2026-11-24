# Unlifted singular-value density and propagation at nonnegative mass

Human operator Li Botao. OpenAI Codex. Use the unsigned norm $F_k$ of the complete original source tensor and the dimensionless parameters of the [signed-window proof](sign.md). Let $0<d\le d_0(\beta)$, $L_d=\lfloor1/(64\sqrt d)\rfloor$, and take all fine periods at least $2L_d$. Then $L_d\ge32$. Denote expectation under the normalized $e^{-\beta E}F_k$ law by $\mathbb E_{F_k}$ whenever that density has positive integral. The fine one-particle space has dimension $12V$. For every $0<u\le d$,

$$
\frac1{12V}\mathbb E_{F_k}\operatorname{Tr}1_{[0,u]}(H_0)
\le 2^{-2L_d^4}(u/d)^{5L_d^4/32}.                                  \tag{1}
$$

Here $1_{[0,u]}$ is the spectral projection. In particular there is no volume prefactor. The mass used in $F_k$ can be arbitrary.

Partition into the boxes of side lengths between $L_d$ and $2L_d$ in the signed-window proof, now keeping that partition fixed throughout $0<u\le d$. Removing crossing edges decreases the quadratic form. The min–max principle bounds the global count by the sum of local counts. A box with $v_B$ sites contributes at most $12v_B$ times the indicator of a local mode below or equal to $u$. Repeat the box proof at energy $u$ with $h^2=1024u$. Its Poincaré bound still holds since $2L_d^2u\le1/2048$. Each required local bad test costs at most $6[2304D(\beta)u]^5\le2^{-128}(u/d)^5$. There are at least $v_B/32$ such tests in a single parity class. Hence the box probability is bounded by $16\,2^{-3v_B}(u/d)^{5v_B/32}$. Multiplying by the dimension, adding the box volumes, and using $v_B\ge L_d^4$ proves (1).

For $m\ge0$ write $|D_W(m)|=(D_W(m)^\dagger D_W(m))^{1/2}$. A subspace on which $\|D_W(m)\psi\|\le u\|\psi\|$ satisfies

$$
\langle\psi,(H_0+m)\psi\rangle
=\operatorname{Re}\langle\psi,D_W(m)\psi\rangle
\le u\|\psi\|^2 .
$$

Thus (1) bounds the normalized expected singular-value count as well. Write $b=5L_d^4/32$. For every $0<p<b$, integration of the count against $p u^{-p-1}du$ gives

$$
\frac1{12V}\mathbb E_{F_k}\operatorname{Tr}
  [|D_W(m)|^{-p}1_{[0,d]}(|D_W(m)|)]
\le d^{-p}2^{-2L_d^4}\frac{b}{b-p}.                                 \tag{2}
$$

Indeed $s^{-p}=d^{-p}+\int_s^d p u^{-p-1}du$ for $0<s\le d$. Equation (1) at arbitrarily small $u$ eliminates the zero atom. In particular (2) plus $d^{-p}$ bounds the full moment independently of the volume. Any prescribed finite $p$ is allowed once $d$ is chosen sufficiently small and the periods fit its boxes. At $m=0$ this applies to the original normalized thermal law with $k=0$, since the oriented Pfaffian is nonnegative by accretivity and positive-mass continuation.

**A bound between sites, uniform in the containing volume.** Set $0\le m\le1$ and $M=9$, the [uniform Wilson norm bound](../../../stage30_20261124/wilson/joint_density_norm.md). For $n\ge1$ and $x\in[0,M^2]$, let

$$
p_n(x)=
\frac{T_n((M^2+d^2-2x)/(M^2-d^2))}
     {T_n((M^2+d^2)/(M^2-d^2))},
$$

where $T_n(\cos t)=\cos(nt)$ is the Chebyshev polynomial. It has $p_n(0)=1$, $|p_n(x)|\le1$ on $[0,d^2]$, and $|p_n(x)|\le2\exp(-2nd/M)$ on $[d^2,M^2]$, by $\log((M+d)/(M-d))\ge2d/M$. Write $B=D_W(m)^\dagger D_W(m)$. The quotient $(1-p_n(x))/x$ is a polynomial of degree at most $n-1$. Its evaluation at $B$ times $D_W(m)^\dagger$ has hopping range at most $2n-1$. At fine sites $x,y$ whose graph distance is at least $2n$, only the remainder $p_n(B)D_W(m)^{-1}$ contributes to the inverse between them. The singular values of this remainder are $|p_n(s^2)|/s$, where $s$ runs over those of $D_W(m)$.

The $F_k$ law is translation invariant: a lattice translation, including the thermal sign when moving the seam, acts unitarily on all row positions in the defining supremum. For the remainder, its expected squared Hilbert–Schmidt norm summed over the source site at fixed output site equals its expected total squared Hilbert–Schmidt norm divided by $V$. This also bounds any single source site. With $b=5L_d^4/32$, equation (2) therefore yields

$$
\mathbb E_{F_k}\|(D_W(m)^{-1})_{xy}\|_{\rm HS}^2
\le 12d^{-2}\left[
  2^{-2L_d^4}\frac b{b-2}+4e^{-4nd/M}\right].                       \tag{3}
$$

No global good-configuration probability appears in this estimate. At fixed $\beta$, take $d=n^{-1/3}$ once $n^{-1/3}\le d_0(\beta)$. Since $L_d\ge (128\sqrt d)^{-1}$, (3) is bounded by $C n^{2/3}\exp(-c n^{2/3})$ with positive numerical constants, on every torus with periods at least $2L_d$. On cubic fixed-physical-volume refinement with $g^2=K/\log N$, this choice also works at distances at least a fixed positive multiple of $N$, for all sufficiently large $N$. The estimate concerns the original inverse under a specified positive tensor norm law. At negative mass (1) still holds for $H_0$, whereas the passage to (2) for the Wilson inverse used $m\ge0$.
