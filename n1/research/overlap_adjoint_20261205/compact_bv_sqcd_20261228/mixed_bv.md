# Ward identities and the global ghosts for mixed local sources

## 1. Result

Take the conditional [mixed Euclidean products](mixed_extension.md), denoted by $T$, and their separated field space $V$. Let $W$ be any product of separated physical point fields with positive distance from the active test support. We use the untwisted reference state to identify local fields and the measured coefficients. The identities then hold in every sector of [Connected groups](connected_groups.md), and in particular for its normalized sum.

We prove a local identity for **any** constant-coefficient differential combination of the labels that is zero at separated positions. This includes the current divergences, the equations which have been identified as separated nulls, and the relation between differentiating a field and differentiating its test. It gives the full contact action of one differentiated current, including the derivatives of a nonconstant spinor test. For the global ghosts it gives a master equation on sources for arbitrary mixed vertices, including their coincidences, in the new prescription. The output on every incident subset is a finite sum of ordinary local fields and a numerical coefficient on finite test jets. We do not use the engineering weight bound on contacts of [the original simple-group prescription](simple_contacts.md). The bounds for the new extension are weaker.

The proof below has two distinct ingredients. Locality forces the unexplained part of an identity onto a complete diagonal. The quantitative approximation and local expansion identify **which operators** can multiply that distribution. Support on the diagonal alone would not give the second assertion.

## 2. Resolving a differentiated relation

Give every input a positive multiplicity $m_i$ as in [Physical BV](simple_bv.md). An integrated identity is allowed and simply integrates its test. First omit these passive inputs. Let $L$ have definite parity and be a linear combination of slots
$$
              L(g)=\sum_a \phi_{V_a}(\partial^{\gamma_a}g),
         \qquad \sum_a(-1)^{|\gamma_a|}\partial^{\gamma_a}V_a=0
                             \quad\text{at separated points}.       \tag{1}
$$
The second equation is an equality of physical fields, with all their derivatives on the separated functions. In a completed product the left side in the first equation means differentiation of the **full joint test** in the specified argument separately for every term. In particular a physical derivative label and a differentiated test are different inputs before this calculation.

For a list $I$ of active undifferentiated slots there are unique rules $C^L_{0A}$ such that
$$
 T(L,F_I)(f;W)
        =\sum_{\varnothing\ne A\subset I}
                  \epsilon(A,I\setminus A)\,
            T(C^L_{0A},F_{I\setminus A})(f;W).                     \tag{2}
$$
The relation is placed first, and $\epsilon$ is the unshuffle sign on the remaining slots. A term $C^L_{0A}$ consumes exactly $0,A$ and returns a single field of parity $|L|+|F_A|$ with a finite set of normal derivatives on $f$ restricted to their common diagonal. Its constant part instead integrates the resulting test in the common position. In all cases it is the **completed** product with the other positions that follows this operation. There is no derivative on an exterior measurement by convention. If an input in $I$ is a passive identity it is integrated separately, and rules consuming it are zero.

The following choices make the normal derivatives unambiguous. For a current let its position have multiplicity zero. For an ordinary differentiated input in (1) it may instead carry positive multiplicity. On the consumed block $J=\{0\}\cup A$ set
$$
 y=\frac{\sum_{i\in J} m_i x_i}{m_J},\qquad
 m_J=\sum_{i\in J}m_i,\qquad D_J=\sum_{i\in J}\partial_{x_i},
 \qquad d_i^J=\partial_{x_i}-\frac{m_i}{m_J}D_J .                    \tag{3}
$$
Use a fixed independent basis after the relation $\sum_i d_i^J=0$ in each coordinate. For a current this is equivalently the current displacement $x_0-y$ and independent relative coordinates among $A$, with normal derivatives in this basis. In this version the derivatives **among $A$** hold $x_0$ and $y$ fixed. In every choice use normal derivatives of the test, with any sign included in the coefficient. This specifies an ordinary basis on the relative variables $u$ with $u=0$ the coincidence. The output has multiplicity $m_J$.

### Proof of (2)

Proceed by increasing $|I|$. For the empty list (1) suffices, using only separated exteriors. For a nonempty list subtract the terms of (2) on all proper incident subsets and call the difference $D(f;W)$. It vanishes where all positions can be split into two separated blocks with the distinguished slot in the first. In fact, on a neighborhood with fixed cross margin, apply the earlier identity on that block, with the other block approximated by separated outputs of Mixed products (2). For a fixed approximation the earlier identity applies on every slice, and its finitely many terms survive passage to the limit beside the second block by (4)–(6) there. For example replace the first block by an approximation at the same scale, choosing its precision larger than the fixed absolute exponent of the second. The error goes to zero by (4) and the joint limit is (6). This also works for the changed derivatives and fewer active slots on the right. No incident subset crossing the split contributes on this neighborhood. A finite smooth partition proves vanishing off the complete diagonal. This argument applies to any fixed number of disjoint exterior products as well.

The test order $k$ of $D$ is finite and can be chosen independently of the exterior by Mixed products (3)–(4), including the finite number of proper rules already found. It follows that
$$
                    D(f;W)=\sum_{|\alpha|\le k}
                      U_\alpha(\cdot;W)(\partial_u^\alpha f(\cdot,0))
                                                                  \tag{4}
$$
with distributions in $y$. Indeed subtract a normal Taylor polynomial with a cutoff and then multiply the remainder by a shrinking normal cutoff. Its norm through order $k$ tends to zero. For mixed $y,u$ derivatives this follows by Taylor expansion of the corresponding tangential derivatives, all of whose relevant normal jets vanish. The difference is supported away from $u=0$. Prescribing one normal jet freely shows uniqueness.

Choose a smooth compact bump $g$ of integral one and a smooth compact $\chi=1$ near zero. For $s\downarrow0$ test $D$ on
$$
                f_{s,z,\alpha}(y,u)
                =s^{-4}g((y-z)/s)\,\chi(u/s)\,u^\alpha/\alpha!.
                                                                  \tag{5}
$$
By (4) this gives exactly the smoothed distribution $U_\alpha$ at $z$. We claim it differs from the evaluation of a **finite list** of local fields at $z$ by $o(1)$ uniformly on compact sets of $z$ a fixed distance from $W$, for some coefficients independent of $z,W$ and of the functional. To prove this use (4) of Mixed products on each term defining $D$, taking the dyadic $t$ comparable to $s$ and a fixed precision larger than all powers lost from the test derivatives of (5), the relation (1), the earlier rules and the fixed test orders. Those orders are independent of the precision. The resulting error tends to zero. After the relevant root integrations all the output positions lie within $C s$ of $z$, and their total $N_{Cs}$ cost is bounded by $C s^{-B}$ for some finite $B$, by (3) there. Enlarging the radius by a fixed factor only decreases this cost. The measures are translations of the same measures as $z$ varies. Choose a half-integer $b>B+2$ and apply [Unequal internal distances (2)](nested_scales.md) to these configurations. The error is $o(1)$ at the fixed exterior gap and the local coefficients are the translations of one vector $v_{\alpha,s}\in V_{\le b}$. This includes the unit. This proves the claim.

The coefficients actually converge. Integrate in $z$ against fixed smooth compact tests and use a finite set of exterior words in the untwisted state chosen to separate $V_{\le b}$ in these tests. They exist by the finite measurements of Unequal internal distances section 1 and smooth approximation to evaluation. Thus the matrix of these linear functionals has a left inverse. The left side in (5) converges on the integrated tests by distributional convergence in (4), so the coordinates of $v_{\alpha,s}$ converge by applying that inverse. The same vectors therefore represent $U_\alpha$ on **all** separated tests by the claim and (4). This proves (2) including the assertion about the output space and sector independence. If two sets of rules give the same identity, test the smallest subset on which they differ with freely prescribed normal jets and the same separating measurements. Its coefficients must agree. This proves uniqueness and also the covariance statements under change of normal basis, compatible permutation of labels and spin rotations.

## 3. An unavoidable contact

Consider a single Maxwell color. Use $\chi$ with the normalization of [Maxwell](maxwell.md) and the exponent convention in [Torus (1)](torus.md). The separated relation is $C\slashed\partial\chi=0$. Written with distribution derivatives the two-point coefficient in the present prescription has
$$
       C\slashed\partial_x\,T(\chi(x),\chi(y)^T)
           =-\mathbf1\,\delta(x-y)+
                         \sum_{|\alpha|\ge1} c_\alpha
                                  \partial^\alpha\delta(x-y)        \tag{6}
$$
in vacuum expectation. Indeed the locally integrable extension of the two-point function has multiplier $i\gamma\cdot p\,C^{-1}/p^2$ and multiplication by $i C\gamma\cdot p$ gives $-\mathbf1$. The difference of any two translation invariant extensions is supported at $x-y=0$ and is a finite sum of derivatives of the delta in that variable. The derivative acting **after** this extension adds at least one derivative to every such term. Hence the coefficient of the plain delta in (6) cannot change. In particular the prescription with physical derivative labels does not silently set the differentiated-test insertion to zero. With (1) the extra minus for a first derivative of the test must be included in representing the left side of (6).


## 4. From a nonconstant profile to a global operation

Take the total current $J^X_\mu$ of Connected groups sections 4–5 and Mixed fields section 5 for
$$
                     X=q_\alpha,\quad \bar q_{\dot\alpha},
                             \quad p_\nu .
$$
For translations use the stress tensor. The associated differentiated relation in (1) is $\sum_\mu J^X_\mu(\partial_\mu h)$. This uses the **positive** derivative of the test in the enclosing convention. Conservation on the complement of the insertions is exactly the separated null hypothesis. Equation (2) therefore gives a local identity on the full joint test, including for independent spin components and nonconstant $h$. In particular derivatives of the current profile survive through derivatives in its displacement in (3).

For the plateau take $h=1$ on a neighborhood of all active projections, $h=0$ near the exterior, compactly supported. The differentiated test has disjoint support from the entire active list, so the left side of (2) factors. On the right, keep precisely the terms with no derivative in the current displacement, combining them as $R_X(F_A)$ with output multiplicity $m_A$. Thus on the graded symmetric coalgebra of source lists put
$$
       r_X(F_I)
         =\sum_{\varnothing\ne A\subset I}
            \epsilon(A,I\setminus A)\, R_X(F_A)\,F_{I\setminus A}.    \tag{7}
$$
Only the one output on each subset is new. A contribution of the identity is kept as an integrated unit. Give it the corresponding multiplicity. No operation consumes a unit. On tensor inputs the test of the output is a finite sum of products of ordinary derivatives of the incident tests at the common argument. For a general joint test use the normal derivative and restriction directly. The unary operation is the physical action on $V$ by the separated current identities, in particular the graded sum of [Mixed fields (8)](mixed_fields.md).

For homogeneous $F_I$ write $|F_I|$ for its total parity. There is an equivalent exterior test of (7),
$$
       T(r_X F_I;W)
         =-(-1)^{|X||F_I|} T(F_I;X W).                              \tag{8}
$$
Here $X W$ is just the **separated**, graded single-letter action on the exterior. To prove it evaluate the plateau beside the separated approximations of Mixed products (2) to $F_I$. The current itself is an independent exterior throughout. On every separated output word $P$ enclosing the active labels gives $X P$ by the factor currents, and the separated global Ward identity gives $S((X P)W)=-(-1)^{|X||P|}S(P(X W))$. Both hold with the multipliers by Connected groups and Mixed fields. For Euclidean points they follow also by smoothing on disjoint balls, then using the smooth separated functions including derivatives. Integrate the terms with the measures of the approximation. Pass to the limit on the current side by the fixed-position estimates uniformly on its support (or by disjoint factorization), and on the other side by (4) of Mixed products with the transformed exterior. This proves (8), including $W=1$. No estimate on a differentiated bare Pfaffian is involved in this passage.

For translation invariance one can check the full common derivative. With the convention $\partial_\nu\phi(f)=-\phi(\partial_\nu f)$, translation invariance of the joint kernel and (8) imply
$$
              T(r_{p_\nu}F_I)(f;W)
                       =-T(F_I)\left(\sum_{i\in I}\partial_{i,\nu} f;W\right).
                                                                  \tag{9}
$$
In fact the left side is the negative sum of the derivatives in the exterior points. Before the integrations in $f$, this is the sum of the active distribution derivatives. The unit contributions integrate consistently. One can also apply (2) to each relation $\phi_V(\partial_\nu g)+\phi_{\partial_\nu V}(g)$ and add. This gives the same rule by uniqueness, after changing to the normals of (3). This extra test distinguishes an output derivative from differentiating the full product at a single input.

## 5. Closure as contact coefficients

The sum (7) is a coderivation for the unshuffle coproduct, since the output travels with its entire incident subset. When composing two such operations, the disjoint incident terms cancel in the graded commutator. For the one-output part in order $X$ after $Y$ the coefficient is
$$
       \sum_{\varnothing\ne B\subset A}
            \epsilon(B,A\setminus B)
           R_X\big(R_Y(F_B),F_{A\setminus B}\big).                  \tag{10}
$$
An integrated unit in the inner output contributes zero here. The normal derivatives in (10) at successive coincidences are still normal to the final coincidence. In fact an inner $d_i^B$ kills functions of the final center. The derivative of an outer output argument $x_B$ lifts to $D_B$. Its outer normal is $D_B-(m_B/m_A)D_A$, a sum of $d_i^A$. This is why multiplicity is added when a subset is consumed. Constants in (3) ensure that these derivative choices commute. There is no derivative on a remaining exterior slot.

Equation (8) is valid with previously collapsed slots since their supports remain inside the original supports. Apply it twice, first to the outer operation. The result for $r_Xr_Y$ on $F_I$ is $(-1)^{(|X|+|Y|)|F_I|+|X||Y|} T(F_I;YX W)$. Its graded commutator is therefore the right side of (8) for $[X,Y\}$. The bracket on the separated fields is known by Connected groups (7)–(10) and Mixed fields (8), with common coefficient $A>0$. Testing the **smallest** potentially different incident subset now proves
$$
 \begin{split}
      \{r_{q_\alpha},r_{\bar q_{\dot\beta}}\}
                     &=A t^\nu_{\alpha\dot\beta}r_{p_\nu},
                       \qquad t^\nu=(\gamma_\nu C^{-1})_{+\,-},\\
      \{r_{q_\alpha},r_{q_\beta}\}
         &=\{r_{\bar q_{\dot\alpha}},r_{\bar q_{\dot\beta}}\}=0,
                  \qquad [r_{p_\nu},r_X]=0.                         \tag{11}
 \end{split}
$$
Indeed the difference has only the one-output coefficient left on that subset, by (10) and the induction on smaller sets. Prescribe its independent normal jets and use the fixed untwisted probes of section 2. Even a numerical output is detected, by including the vacuum measurement. Thus (11) holds as equality of **list operations**, a stronger assertion than checking their expectation on the empty exterior. For a unit output with an integrated test we identify the resulting scalar. The argument on free normal jets applies to products of independent tests by their density on compact joint supports.

## 6. Source action, finite QME and scheme dependence

Use source coordinates of the same parity as the slots, including numerical ones. Let $Z$ have constant term one and Taylor coefficients the normalized $T$ in the chosen physical state. Denote the dual derivations by $L_X F=-(-1)^{|X||F|}F\circ r_X$ on formal functions. With commuting $x^\alpha,y^{\dot\beta}$ and odd $\tau^\nu$ of ghost number one, use the **single** set of coordinates $j$ for all sources and ghosts and put
$$
 \begin{split}
      s={}&x^\alpha L_{q_\alpha}+y^{\dot\beta} L_{\bar q_{\dot\beta}}
                 +\tau^\nu L_{p_\nu}
                   - A x^\alpha t^\nu_{\alpha\dot\beta}y^{\dot\beta}
                                                   \partial^L_{\tau^\nu},\\
        S_{\rm src}={}&\log Z+\sum_i(-1)^{|j^i|}j_i^* s j^i .
                                                                  \tag{12}
 \end{split}
$$
By (11) and (8),
$$
           s^2=0,\qquad s\log Z=0,\qquad
                        (S_{\rm src},S_{\rm src})=0 .              \tag{13}
$$
The pair of different spinor ghosts is unrestricted. The derivative of the translation ghost cancels their mixed square. This is the source bracket of [Physical BV](simple_bv.md). At fixed input order each insertion uses the finite jet operations just proved. For an ordinary finite-dimensional QME use [Finite source actions](finite_source_bv.md) (1)–(7). Its optional filtration estimate is not needed. On any finite choice of seed tests and multiplicity and step bounds, close the spans from lower steps by (7), giving one step to a spin action and two to a translation. Every step is finite by section 2. The coordinate in a new step uses only lower steps, and the single ghost block has zero diagonal derivative. The evaluation intertwines the differentials by the same polynomial chain rule there. Hence the resulting $S_f$ satisfies $\Delta S_f=0$ and $\Delta \exp(S_f/\hbar)=0$ in addition to the classical equation. This realizes any prescribed finite set of these coefficients without a distributional trace on infinitely many source coordinates.

For clarity, contact coefficients can depend on the prescription. For example the following finite change illustrates why keeping only the unary matrices in (12) is unsafe. In a Maxwell color choose a nonzero spin component of $q\chi$ linear in curvature. Add to $T$ a finite pair contact on two curvature slots given by the invariant inner product on two-forms times an integrated unit on the diagonal, with coefficient $\lambda$. Extend by partitions into such pairs and unused singletons, acting on the original product of the unused slots. This is a triangular invertible operation $B$ on lists, whose inverse has coefficient $-\lambda$ by cancellation of the chosen disjoint pairs. It commutes with the coproduct, because each output and its complete incident pair occur on one side. Thus $T'=T B$ has $r'_X=B^{-1}r_X B$. In the two-slot component on $(\chi,F)$ the change is
$$
             R'_q(\chi,F)-R_q(\chi,F)
                = -\lambda\, \langle q\chi,F\rangle_{\Lambda^2}
                                      \ \mathbf1_{\rm diag} .       \tag{14}
$$
Here use the linear polarization of $F$ in the dual two-form basis with the indicated nonzero component. The term on $(\chi,qF)$ has no curvature pair. This calculation uses the physical independent labels and no identification of a test derivative with a derivative label in a collision. A real $\lambda$ and a reflection-compatible pairing preserve the class-map construction on disjoint halves. Equation (14) is a change of local source coordinates, while the undifferentiated delta in (6) is fixed by the propagator.

The product in (12) is obtained by limits and a chosen renormalization of **physical gauge-invariant** mixed fields. The compact microscopic gauge-ghost, Euler-insertion and broken SUSY algebra is the one in [BV](bv.md) and [Centered BV](centered_bv.md). No exact supersymmetry at finite spacing or simultaneous estimates on all of its unmodified microscopic rows follow from (13).
