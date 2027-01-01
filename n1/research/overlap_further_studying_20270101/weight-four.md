# A physical secondary representative and the weight-four test

Use the conventions and conditional theorem of [filtered.md](filtered.md). Assume also R/physical.md, Theorem 9, with its associated graded table and ray bounds, and the chiral Ward and constancy inputs of R/condensate.md. The construction below gives representatives in the physical filtered complex. We work over $\mathbb C$ at fixed physical normalization. No assumption of a formal inverse loop parameter enters these constructions.

## 1. A bounded homotopy for the chiral square

Write $S$ for the reflected gluino bilinear, $L=\mu(S,-)$, and $\xi=\omega(S(x)S(0))$ for $x\ne0$. Then
\[
                   \mu(S,S)=q x+\xi\,1,\qquad w(x)\le 11/2 .
\]
Indeed the unit component of the sphere is $\xi$ and survives passage to the homotopy class on closed inputs since $\omega q=0$. The remaining centered field has $n=0$, charge zero and dimension at most six. At this filtration bound its cohomology vanishes by the table, hence it has the displayed bounded primitive. Here and below bounded refers to the filtration, with no norm claim uniform in the cutoff.

Choose an associator homotopy $A$ so that $\{q,A\}=\mu(\mu(S,S),-)-L^2$. Choose a strictly unital representative by defining multiplication on unit inputs to be the identity, an allowed filtered homotopy modification by §2 of the product proof. Put $h=\mu(x,-)-A$. Then
\[
        [q,L]=0,\qquad \{q,h\}=L^2-\xi\,\mathrm{id},
        \qquad w(h a)\le w(a)+11/2 .                   \tag{1}
\]
The increase in $\beta$ is at most six. This proves the physical homotopy needed in the secondary construction for this sphere prescription under the stated inputs. The $x$ used here need not be the specified microscopic instanton insertion $x_2$.

## 2. Normalization of the first image

Take a closed lift $X$ of $(6,2)$ with $w=7$. The closed product $LX$ has no class through $w=10$ at $n=2$ and charge zero. Thus $LX=qw$ with $w$ here denoting an odd field of dimension at most $19/2$. Define
\[
        Y_{\rm sec}=hX-Lw,\qquad qY_{\rm sec}=-\xi X. \tag{2}
\]
Its dimension is at most $25/2$ and left weight $5/2$. For $\xi\ne0$ its symbol in associated graded cohomology at $(10,5)$ is nonzero. If the symbol were exact, subtracting a boundary would lower the filtration of this primitive. After cancellation there is no intermediate allowed grade between $N=10$ and $6$ for this input, and at $6$ the target $X$ is nonexact on the graded complex. Thus (2) fixes the sign and scalar **in the secondary normalization**. For fixed $[X]$ and $S$, any choices give the same source class because the first lowering differential is injective there. The comparison to an independently normalized perturbative polynomial $Y$ still requires the change-of-basis scalar.

This extends the argument of [Quantum-BPS-Ring, §9](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/09-secondary-pairing.md) to the physical sphere under the analytic hypotheses of the first note. It gives no value for the common-subtraction difference $\nu_{\rm prod}-\nu_Q$ in the instanton measure convention.

## 3. One scalar relation suffices

Use $E=H(D_0)$ in the notation of the product proof. Write $C$ for a closed physical lift of $C_4$ of dimension eleven. Let $N_X=\mu(X,-)$. Denote by $p,u$ the two physical scalars
\[
            [X]^2=p[Z],\qquad [S][C]=u[Z]\quad\text{in }E .
\]
Here $Z$ is any fixed generator of $(12,4)$. No nonzero multiplication is assumed in these definitions.

**Proposition.** Suppose $\xi\ne0$. The two weight-four arrows have rank one if $p\ne0$ **or** $u=0$. Equivalently, it suffices to prove that there exists a finite $\rho\in\mathbb C$ such that
\[
                      u+\rho p=0.                         \tag{3}
\]
The formal manuscript predicts $\rho=1/3$ in its conventions. No separate nonvanishing detector is needed if (3) has been established physically.

*Proof.* The derivation of [filtered.md](filtered.md) gives
\[
              d([Y_{\rm sec}][X])=-\xi p[Z].
\]
This proves the rank at $(16,7)$ when $p\ne0$. To see the other case and to fix a source at $(14,5)$ in both cases, choose $\rho$ in (3). Then
\[
       qv=LC+\rho N_X X,\qquad \dim v\le 27/2.
\]
In fact (3) removes the top graded class at dimension fourteen. At $n=4$ and charge zero the smaller possible reduced grades are $N=8,4,0$, with no cohomology. Lifting the primitive therefore requires no extra assumption. This is a finite descending argument, valid even if the representatives contain contractible pairs.

By commutativity and associativity up to filtered homotopy there is an odd $K$ with $\{q,K\}=LN_X-N_XL$ and dimension shift at most $19/2$. The matric source
\[
           U=hC-Lv+\rho(N_X w+KX)
\]
has dimension at most $33/2$, left weight $9/2$, and satisfies
\[
 qU=(L^2-\xi)C-L(LC+\rho N_X X)
                 +\rho(N_X LX+LN_X X-N_X LX)=-\xi C .
\]
As for (2), the symbol of $U$ must be nonzero at $(14,5)$. Now $C$ is exact. In final cohomology $L$ is invertible by (1) and exchanges the two charges at weight four. Thus $Z$ is also exact and Theorem 9 forces the rank at $(16,7)$, including when $p=u=0$. This gives only $1,S$ at $n\le4$. $\square$

One can choose the last source directly. If $p\ne0$, use $\mu(Y_{\rm sec},X)$ with target $\mu(X,X)$. If $p=u=0$, take a closed lift $Z$ of dimension fourteen. The product $LZ$ through dimension seventeen is exact because the only allowed charge-two class there, $C$, already has a primitive through $33/2$. For $qz=LZ$ through this bound, use $hZ-Lz$, of dimension at most $39/2$, with image $-\xi Z$.

## 4. What the hypotheses leave free

The exceptional pattern $p=0,\ u\ne0$ is consistent with the filtered algebra and the rank table alone. Here is a finite model of the displayed sector through $N=16$. Set $\xi=1$. Take a unit and an even $S$ with $S^2=1$. Give the square-zero ideal two free modules over this algebra generated by $C$ and $U$, with $SC=Z$ and $SU=V$. Use the grades of the table for these four elements. They are closed. Add $X,Y$ with $qY=X$. Take $\mu(S,X)=\mu(S,Y)=0$. Take $S$ to act by exchange on the two free modules and on $1,S$. Include the other two graded survivors $(14,2),(16,4)$ in another such free module. Set products within the ideal to zero. This is a unital graded commutative filtered chain product. Its only associativity defects, up to order and sign, are $(SS)a-S(Sa)=a$ for $a=X,Y$. The contracting homotopy $X\mapsto Y,\ Y\mapsto0$ on those slots costs exactly the two $S$ grades and supplies the filtered associator. All other slots have zero homotopy. Thus associativity up to filtered homotopy, (1), the table and $dY=X$ coexist with surviving $C,Z$. This model makes no statement about realizability by the actual separated correlators.
