# A vanishing range for the Hamiltonian differential

Use the odd scalar Taylor coefficients $x_A$ of [Pencil](Pencil.md), with $|A|>0$. Set
$$
 \sigma_M=\sum_{U<V,\ U+V=M+(1,1)}\det(U,V)x_Ux_V,
 \qquad \partial x_A=\sigma_A .                                     \tag{H1}
$$
Order by total degree and then first coordinate. Extend $\partial$ by the odd product rule. It increases length $r$ by one and derivative cost $j$ by two. The index $M=0$ is allowed on $\sigma$ only. If $x(z)=\sum x_A z^A$, then $\partial x(z)=x_{,1}x_{,2}-\sigma_0$. Applying $\partial$ to $x_{,1}x_{,2}$ kills the repeated odd factors and cancels the two mixed derivative terms. Thus $\partial\sigma_M=0$ for all $M$. In particular this is a complex. The determinant is the structure constant of the Poisson bracket of the two monomials modulo constants, and the maps are equivariant under derivative $SL_2$.

**Theorem.** For $r\ge9$ the incoming differential is onto in all derivative representations whenever
$$
                  c(r)\le j < c(r+1)-3 .                          \tag{H2}
$$
In particular every fixed excess $j-c(r)\ge0$ is covered at sufficiently large length. At the minimum $j=c(r)$ the complete cohomology for all positive lengths consists of one scalar at each of
$$
                         (r,j)=(2,2),\ (5,8),\ (7,14).             \tag{H3}
$$
The further statement in §3 realizes the incoming images at the minimum by variations of bilinear products. The differential here acts on a scalar exterior algebra. The color differential $\delta$ in [Minimum](Minimum.md) is a separate map.

## 1. Eliminating the largest order

More generally use letters $|A|\ge a$ with any $a\ge1$, keeping just these letters in (H1). This is the dual bracket for Hamiltonians of degrees at least $a$, modulo constants if $a=1$. The bracket closes since $2a-2\ge a$ for $a\ge2$. Let $c_a(r)$ sum the orders of the $r$ cheapest distinct letters in this alphabet. Write $b=c_a(r+1)-c_a(r)$, and choose any $m\ge\max(a,3)$ with
$$
                   0\le j-c_a(r)< b-m .                          \tag{H4}
$$
Every word at this length and cost contains **all** degree-$m$ letters. Omitting even one would increase the minimum by $b-m$, since it would be replaced by a cheapest unselected letter.

In a target word choose a largest letter $V$ of degree $D\ge m$, and a degree-$m$ letter $U$ with $\det(U,V)\ne0$. One of the two coordinate powers works. Remove both and insert
$$
                         M=U+V-(1,1).
$$
Both coordinates are nonnegative and $|M|=D+m-2>D$. This gives a nonzero source word of length $r-1$ and cost $j-2$. In its differential, a term obtained by splitting $M$ must restore $U$, since every nonzero target word contains $U$. The other restored letter must then be $V$. The coefficient is $\pm\det(U,V)$. All other terms keep $M$ and have strictly larger maximum degree. These are the only alternatives, including when $D=m$.

Eliminate words in decreasing order of their maximum degree. This terminates since the maximum is at most $j-c_a(r-1)$. It gives a right inverse over the rationals. The same argument applies to any fixed total multi-index, with the corresponding shift of $(1,1)$ on the source. Equivariant surjectivity on each isotypic component follows by complete reducibility in finite dimensions. Taking $a=1,m=3$ proves (H2), including $r=9$ where $b=4$. For letters starting in degree three use $c_3(r)=c(r+5)-8$. The conclusion also passes to any compatible quotient in which the incoming map is induced on these components.

The strict inequality in (H4) matters to this elimination. At $(r,j)=(9,21)$ a word can miss a cubic. A split into a different cubic and a different quartic may then survive at the same maximum. This tests the proof method only. It gives no nonvanishing claim at equality.

## 2. The small lengths

Write $W_i=\operatorname{Sym}^i\mathbb C^2$. The filled layers are determinant lines and hence trivial under $SL_2$. For even $r\ge4$ at the minimum, [Pencil](Pencil.md) spans by products of $\sigma$'s. Some factor has positive index because $c(r)>r$. Replacing it by the corresponding $x$ gives a primitive.

At length one the doublet maps injectively since $\sigma_{(1,0)}\ne0$. At length two the closed scalar $\sigma_0$ has no source of length one and cost zero. At length three the space is $W_2$, and the image of $x_{(2,0)}\sigma_0$ is nonzero by the pair $(1,1),(2,0)$, so again the map is injective.

At lengths five and seven the outgoing spaces vanish by cost. At length five the filled scalar has incoming pattern $(1,1,2,2)$ only, giving $\Lambda^2 W_2=W_2$. At length seven the target is $\Lambda^2 W_3=W_4\oplus W_0$. The only incoming patterns at cost twelve are
$$
            (1,1,2,2,2,4),\qquad (1,1,2,2,3,3).
$$
Their representations are $W_4$ and $W_2\otimes(W_4\oplus W_0)$. Neither contains a scalar. These small decompositions follow by listing the weights of $W_i$ in steps of two.

Let $L$ be the ordered wedge of all five letters through degree two. Then
$$
 F=x_{(0,2)}\sigma_0\sigma_{(2,0)}=2L,\qquad \partial F=0 .
$$
In the product with $\sigma_{(2,0)}$, only $(1,1),(2,0)$ remains. Closedness also follows from $c(6)=11>10$. The same calculation one layer higher gives
$$
 \begin{aligned}
 \partial(x_{(4,0)} F)
     &=-6 L x_{(2,1)}x_{(3,0)},\\
 \partial(x_{(4,0)} F\sigma_{(0,4)})
     &=18 L x_{(0,3)}x_{(1,2)}x_{(2,1)}x_{(3,0)}.                  \tag{H5}
 \end{aligned}
$$
Indeed the factors of order four must split into two cubics and each indicated ordered pair has determinant $-3$. The first image hits the highest line of $W_4$, hence this whole summand. The second gives another proof at length nine. This proves (H3).

## 3. Which minimum images lift to bilinear products?

Use one even color series. Let $E$ evaluate formal products of the jets of $S,J_i,B$ from [Pencil §1](Pencil.md#1-the-three-bilinears). Before evaluation define an odd derivation $D$ commuting with the two formal derivatives $p_i$ by
$$
       DS=0,\quad DJ_i=p_iS,\quad DB=2(p_2J_1-p_1J_2).
$$
The images are again products or sums of products of closed jets. Thus $ED$ gives $\delta$-cycles. For $Z_A$ in Pencil this rule gives $DZ_A=S_A$. In the common-color restriction $R_0$ with $b$ constant, one has
$$
                        R_0 E D=t^{-1}\partial R_0 E .             \tag{H6}
$$
Indeed $J_i$ restricts to $t\,p_i x$, the variation of $B$ restricts to zero, and $\partial\sigma_M=0$. The same checks hold after applying any number of the formal derivatives on the list, by taking Taylor coefficients. The right side is polynomial since $\partial$ kills the terms without $t$.

At $j=c(r)$ and $r+h$ even, the span of the evaluated variations from $(r-1,h+1,j-2)$ maps **onto the full incoming Hamiltonian image times $t^h$**. To see the nontrivial inclusion, we give primitives with only one explicit $x$ when $r$ is even, and two when $r$ is odd, all remaining factors being $\sigma$'s.

The even construction in §2 already has this form. The two odd cases $7,9$ use (H5) and its $SL_2$ translates. At every odd $r>9$ write $r=D_{d-1}+s$ as in Minimum. Remove a top letter $A$ and express the remaining word by the even construction of Pencil. Each product has a factor $\sigma_M$ with $|M|>d$. For $s\ge2$ the last step at length $r-1$ uses order $2d-3>d$. For $s=1$ it fills layer $d-1$ and uses order $2d-4>d$, since $D_3+1=10$ forces $d\ge5$ in this case. With $P$ the remaining product of $\sigma$'s,
$$
      \partial(x_M x_A P)=\sigma_M x_A P-x_M\sigma_A P
                          =\sigma_M x_A P .
$$
The omitted term would have a letter of order above $d$ at the minimum. At $r=1,2,3,5$ the incoming image is zero.

Now lift each explicit $x$ by $Z$, each $\sigma$ by $S$, and supply $B^{h/2}$ for even $r$ or $B^{(h-1)/2}$ for odd $r$. Equation (H6) gives the required powers of $t$. The derivative scalar part can be extracted by compact averaging of the lists. All the counts agree before evaluation and $j+2h$ is preserved. The injectivity in [Minimum](Minimum.md) therefore identifies these images modulo $\delta$-boundaries. In particular, among **scalar** classes at the minimum the quotient by evaluated variations has dimension one at each of (H3) for the allowed parity, and is zero otherwise. At odd total parity the entire minimum vanishes by Minimum.

This argument uses no derivation on classes modulo unknown relations. Nor does it identify a surviving scalar with a physical contact. A further differential or a physical realization can change what survives.

## 4. Integer checks

The [small rank program](minimum_check.py) computes both arrows over the rationals through length nine and checks two independent primitives. Its [output](minimum_check.txt) gives incoming ranks $0,0,0,3,0,4,5,4,1$ in order. The [ordered-product program](top.py) instead extracts (H1) from the two differentiated factors, checks (H5), and tests 29,416 pivots with lower cutoffs $a=3,4,5$ and $m=a$. Its [output](top.txt) includes 40 choices losing strict triangularity at $(9,21)$ in the full alphabet. These computations check signs and examples. The proofs at all lengths are independent of the programs.
