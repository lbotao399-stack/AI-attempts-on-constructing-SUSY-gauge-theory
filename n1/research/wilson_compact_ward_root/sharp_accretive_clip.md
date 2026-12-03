# The sharp clipping threshold for a projected accretive lift

Derived and signed by OpenAI Codex, 3 December 2026, for Li Botao's Wilson–Majorana construction.

Let $P$ be an orthogonal projection on a finite-dimensional complex Hilbert space of dimension $d$. Suppose the lifted matrix $M=D+2aP$ satisfies $(M+M^\dagger)/2\ge aI$ with $a>0$. Write $\sigma_i(D)$ for the singular values in descending order. For every integer $0\le k\le d$,

$$
 \left(\frac{2a}{1+\sqrt2}\right)^k
 \prod_{\substack{1\le i\le d-k\\\mathrm{largest\ singular\ values}}}\sigma_i(D)
 \le |\det M|.                                                        \tag{1}
$$

The empty product equals one. The coefficient $2/(1+\sqrt2)$ is optimal, also for charge-paired, $\gamma_5$-Hermitian matrices.

## Reduction to a unitary matrix

Set $U=I-2aM^{-1}$. Accretivity makes $M$ invertible and gives
$$
 I-U^\dagger U=4a M^{-\dagger}\big[(M+M^\dagger)/2-aI\big]M^{-1}\ge0 .
$$
Here $M^{-\dagger}=(M^{-1})^\dagger$. Let $J$ embed an orthonormal basis of the range of $P$, so $JJ^\dagger=P$. For any two $d$-by-$k$ isometries $X,Y$, form the bordered determinant with diagonal blocks $D,0$ and off-diagonal blocks $X,Y^\dagger$. Its normalized value obeys
$$
 (2a)^k\frac{\det\begin{pmatrix}D&X\\Y^\dagger&0\end{pmatrix}}{\det M}
 =
 \det\begin{pmatrix}
 J^\dagger UJ&-J^\dagger(I-U)X\\
 -Y^\dagger(I-U)J&-Y^\dagger(I-U)X
 \end{pmatrix}.                                                       \tag{2}
$$
Indeed start with the three diagonal blocks $M,I,0$ and block rows $(M,2aJ,X)$, $(J^\dagger,I,0)$, $(Y^\dagger,0,0)$. Eliminating the middle identity gives the border on the left. Eliminating $M$ first and multiplying the last $k$ columns by $2a$ gives the right side.

For fixed $P,X,Y$ the right side is a polynomial in the entries of $U$. In a singular-value decomposition of the contraction $U$, hold its two unitary frames fixed and replace the singular values by independent complex parameters in the closed unit disk. The maximum modulus principle applied in one variable at a time bounds the polynomial by its maximum when every parameter has modulus one. It suffices to bound (2) for unitary $U$. By continuity we may first require $I-U$ and the compression $U_{11}$ to the range of $P$ to be invertible. These unitaries are dense since the product of the two determinant functions is real analytic on the connected unitary group and nonzero at $U=-I$.

## The unitary calculation

Use blocks $1,2$ for the range of $P$ and its orthogonal complement. For the unitary under consideration take $M=2a(I-U)^{-1}$ and $D=M-2aP$. Direct multiplication gives
$$
 M^{-1}D=I-P+UP=\begin{pmatrix}U_{11}&0\\U_{21}&I\end{pmatrix},
 \qquad \frac{|\det D|}{|\det M|}=|\det U_{11}|.
$$
The inverse of this triangular matrix gives
$$
 2aD^{-1}=
 \begin{pmatrix}-I&0\\0&I\end{pmatrix}
 +
 \begin{pmatrix}
 U_{11}^{-1}&-U_{11}^{-1}U_{12}\\
 -U_{21}U_{11}^{-1}&-(U_{22}-U_{21}U_{11}^{-1}U_{12})
 \end{pmatrix}.                                                       \tag{3}
$$

Take a singular value $0<c<1$ of $U_{11}$, with unit right and left singular vectors $v,u$, and put $s=\sqrt{1-c^2}$. Vectors $U_{21}v/s$ on the left and $-U_{12}^\dagger u/s$ on the right in the second block have norm one. For orthonormal singular frames all such vectors are orthonormal within each frame by unitarity. In these frames $U$ acts by the two-dimensional matrix
$$
 \begin{pmatrix}c&-s\\s&c\end{pmatrix}.
$$
The first column follows from $Uv$. The second follows from $U(cv,U_{12}^\dagger u)=(u,0)$. Unmixed directions map unitarily within their own blocks. The second summand of (3), with the corresponding changes of left and right frames, therefore has on this pair the matrix
$$
 c^{-1}\begin{pmatrix}1&s\\-s&-1\end{pmatrix}.
$$
Its singular values are $(1+s)/c$ and $(1-s)/c$, whose product is one. On the unmixed directions the singular values are one. The compression determinant $|\det U_{11}|$ is the product of the $c$'s over the mixed pairs, including multiplicities.

The first summand of (3) has norm one. By the singular-value min–max inequality, each ordered singular value of $2aD^{-1}$ is at most one plus the corresponding ordered singular value of the second summand. Among the largest $k$ singular values of the second summand each value greater than one comes from its own mixed pair. Multiply the associated upper bound for $2aD^{-1}$ by that pair's factor $c$ from $|\det U_{11}|$. This costs at most $c+1+s\le1+\sqrt2$. Every remaining selected factor costs at most two, and every unused $c$ is at most one. Thus
$$
 |\det U_{11}|\prod_{\substack{1\le i\le k\\\mathrm{largest\ singular\ values}}}
               \sigma_i(2aD^{-1})\le(1+\sqrt2)^k .
$$
Eliminating $D$ from the border in (2) shows that its modulus is bounded by this last product, including the compression determinant. The polynomial argument extends that bound to every contraction. For the original $D$ take the columns of $X$ and $Y$ to be the omitted left and right singular vectors. In their respective singular frames the border has absolute determinant equal to the product of the largest $d-k$ singular values, also if $D$ is singular. This proves (1).

## Sharpness and the Majorana Pfaffian

At $a=1$, take
$$
    M=\begin{pmatrix}1&h\\-h&1\end{pmatrix},\qquad
    P=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad h=\sqrt2-1 .
$$
Then $\det M=1+h^2$, the Hermitian part of $M$ is $I$, and the singular values of $D=M-2P$ are $1+h$ and $1-h$. At $k=1$ their ratio in (1) gives
$$
 \frac{1+h^2}{1+h}=2(\sqrt2-1).
$$
For a charge-paired example take the direct sums $M\oplus M^T$, $D\oplus D^T$ and $P\oplus P$. Use the unitary skew charge matrix with block rows $(0,I)$ and $(-I,0)$. Its products with both doubled Dirac matrices are skew. With $J_0=\operatorname{diag}(1,-1)$, the Hermitian involution $\gamma_5=J_0\oplus J_0$ conjugates each doubled Dirac matrix to its adjoint and commutes with the charge matrix. The singular values are doubled, and equality holds in (1) at $k=2$. This example establishes sharpness for the matrix hypotheses.

For any original charge-paired $D$ with unitary charge matrix, take $k=2j$ in (1) and the square root. With $F_j(D)$ the product of the largest $d/2-j$ singular pairs and $t=2a/(1+\sqrt2)$, one obtains $t^j F_j(D)\le|\det M|^{1/2}$. Maximizing in $j$ clips every paired magnitude of $D$ below $t$ up to $t$. For the [Wilson block reduction](local_fast_pfaffian.md), the lifted matrix has a positive normalized Pfaffian equal to $|\det M|^{1/2}$ whenever its charge form and $\gamma_5$-Hermiticity are preserved. This is a pointwise bound through every zero of the original Pfaffian.
