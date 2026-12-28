# Pure holomorphic BF curvature-square differential is formally one-loop exact

Research-only companion to the actual signed physical leading bridge. The result here is on the explicitly specified **twisted perturbative** source algebra in Li–Liu–Chang v2, not a conclusion about the original untwisted overlap physical coefficient to every order.

## Exact input

Read the user's source, commit f927e3492c1c8b730026041478fcc8ab62741a4a, main.tex blob 03cf6561b8a6c42e03b77ed6a5c686c1da0d7363, especially lines 166 (pure gauge interaction), 1679 (pure gauge BV fibre contraction), 1937 (ordered Wick fibre operation), and 4058–4075 (Eq. 2.3). Eq. 2.3 for \(Q_n\) expressly has \(n+1\) interaction vertices and one marked operator on labelled rooted Laman graphs. With \(n+2\) vertices, the four-dimensional Laman graph has \(2(n+2)-3=2n+1\) edges, each giving one actual BV fibre contraction. The edge count is also the ordinary loop count \(E-(n+2)+1=n\).

Pure holomorphic BF has no matter vertices and no superpotential. With the paper's real totally antisymmetric structure constants, the only interaction is \(-g f_{abc} b_a c^b c^c/2\). The only pure gauge contraction pairs one even b with one odd c (including their holomorphic derivatives), never b-b or c-c. Neither the operatope kernel nor the displacement Taylor coefficients supply new b or c letters. The shift derivatives only remove or differentiate the existing letters; their signs and kernel values do not affect the following field-count bound.

## The exact graph argument

Take \(O_b=\sum_a b_a b_a\) in the invariant component metric, or an invariant two-b quadratic jet with derivatives. Before contractions the \(n+1\) vertices and the insertion give \(n+3\) b letters and \(2n+2\) c letters. A nonzero rooted graph must use all \(2n+1\) propagator edges, each consuming one of each. Every surviving monomial would consequently have
\[
   N_b=(n+3)-(2n+1)=2-n,\qquad
   N_c=(2n+2)-(2n+1)=1 .
\]
For \(n\ge3\) the b supply is negative. Every such graph is zero **before** its scalar kernel integration or any sign cancellation. For \(n=2\) the sole possible output is one adjoint c with some holomorphic derivatives. All color coefficients before external contraction are tensors made from the invariant metric, the invariant structure constants, and the invariant insertion. Therefore for each derivative structure the output coefficient would be an invariant linear functional on \(\mathfrak{su}(2)\). Such a functional is zero: it annihilates every bracket by invariance, and \([\mathfrak{su}(2),\mathfrak{su}(2)]=\mathfrak{su}(2)\). This argument also applies to any semisimple algebra. In particular, there is no need to evaluate a two-loop operatope or to assume paired graph cancellations. Fixed holomorphic derivatives of the input b² cannot evade the same letter count or invariant-color obstruction.

For the undifferentiated invariant component-square \(O_b\), \(Q_0 O_b=0\) by the classical gauge derivation and invariance of the metric. (This separate tree statement is not asserted for arbitrary noncovariantly differentiated b letters.) The exact signed one-loop contraction was independently derived in the earlier LLC benchmark, PR946 head 2d9a93b82e8fe94a80917591c10a662a6266500f, blob 37c14858fe822be588ceb002fb2cffb6d21a86d5. In the LLC convention,
\[
  \boxed{\quad Q O_b=\hbar Q_1 O_b
      =-\hbar\,\frac{C_Ag^2}{32\pi^2}
          \partial_+{}^{\dot\alpha}(b_a\partial_{+\dot\alpha}c^a) \quad}
\]
as a formal complete perturbative equation on this specified operator in this quantization. Here \(\hbar\) denotes the loop-counting parameter; no convergence of its series is used. Budzik–Kulp v3 Eq. (3.36) exhibits the same nonzero one-loop alternating two-letter tensor (with its own propagator/Killing conventions). The normalized number displayed above is the LLC coefficient, not a direct identification with an unmatched BK numerical prefactor.

Writing \(D_b=\partial_+{}^{\dot\alpha}(b_a\partial_{+\dot\alpha}c^a)\), formal nilpotence of the twisted quantum differential in that construction further implies \(Q D_b=0\) over the characteristic-zero formal field after using the above exact nonzero coefficient; one can equivalently compare formal coefficients without inverting \(\hbar\). In particular nothing beyond one loop is needed for the displayed rank-one twisted lift. The classical nontriviality of \(D_b\) is the previously checked formal Cartan derivative read: the pure classical relative differential only produces color brackets, and the indicated Cartan derivative monomial survives.

## What the physical comparison does and does not now say

The separately proved conditional actual selected overlap physical result is \(q_-O=\kappa D\), with the same-reference signed normalized leading value \(\kappa/o_q=g^2/\pi^2[1+o(1)]\) for SU2, the raw component-square and original current normalization. Its independent physical proof used the exact selected physical separated Ward and actual signed index density, not the twisted graph count. In the matching free spin frame and canonical weak coupling this is exactly the one-loop coefficient above, converted by the familiar \(QA/B=-2\zeta\) frame factor. Thus the independently computed physical leading number agrees with the **only possible nonzero formal loop** on the corresponding specified pure twisted polynomial.

The holomorphic all-loop statement is stronger than agreement at leading order but is still only a statement about a specified twisted perturbative operator and its BV-completed dictionary, not every renormalized physical product or field scheme. A fixed unrotated physical MOM operator can acquire a different running scalar normalization or higher finite counterterms. Even in this one-dimensional output channel an identity-leading formal rescale of the input/output can alter all terms beyond the first nonzero coefficient; equality of an independently fixed physical ratio to its one-loop expression requires a complete actual quantum source comparison in that fixed scheme. The original E12 all-word/individual gauge and fermionic contact transformation and the full quantum BV chain map remain unproved. Flat, beyond-all-orders contributions cannot be accepted or excluded on the basis of this exact formal loop truncation. This directly respects the distinction the user requested between the known twist computation and the nonperturbative-definition physical action.

## Additional check: the marked product does not shift this invariant square

The exact marked graph prescription in the same source, §3.3 Eq. (2.31) and its finite-product corollary (lines 3130–3205), has \(n\) interactions, two insertions, \(2n+1\) Laman edges, exactly one uncontracted **auxiliary** marked edge, and hence \(2n\) physical b-c contractions. Take the contracted invariant marked product \(\sum_a b_a\star b_a\) of two literal undifferentiated b letters. The before/after counts are now
\[
  b_{\rm in}=n+2,\quad c_{\rm in}=2n,\qquad
  b_{\rm out}=2-n,\quad c_{\rm out}=0.
\]
For \(n\ge3\) b supply again forbids the term. At \(n=1\) the remaining single b, even with derivatives, has zero invariant linear color coefficient by the same semisimple argument. At \(n=2\) no field survives. There are no differentiated input letters. Equation (2.31) explicitly assigns every \(\lambda_v\) to differentiating surviving output fields; since none survives, all independent \(\lambda_v=0\), including the dependent root source by current conservation. The operatope is homogeneous in the linear current reconstruction at fixed Schwinger ratios: \(y_e\) is linear in the external \(\lambda\). Its positive-order measure consists of two current differentials per each of the \(n\) complementary chords. Therefore the degree-\(2n\) current form is identically zero when all external \(\lambda=0\). Equivalently use the exact graph \(\lambda\)-derivative homogeneity after the marked edge is excluded only from the physical contractions, not from the current conservation/measure. No displacement derivative is available to alter this statement for the undifferentiated b inputs. So the scalar no-output term is zero in this declared marked graph prescription, rather than an omitted free vacuum subtraction.

Consequently the invariant square itself has no marked-product correction:
\[
   \sum_a b_a\star b_a=O_b .
\]
This does not say that every individual colored product or every differentiated pair is equal to its pointwise product, or that the square is quantum closed. There is no contradiction with the exact derivation rule for \(\star\): \(Q_0 b\) is the nonzero color commutator, and the marked products of that variation with a second b have their own corrections. It verifies that the particular invariant b-square representative used in the one-loop-exact twisted action needs no extra marked-product adjustment in this fixed prescription. It is not a statement about the original physical lattice coincident product of two gauge covariant curvature letters; the latter still requires its actual renormalized source dictionary.

Independent review (944math, December 28): Narrow ACCEPT formal pure BF all-loop count in exact LLC Eq2.3 quantization: n+1 bcc vertices plus b² marked root, E=2n+1, each b-c edge removes one each, outputs b=2−n,c=1; n≥3 termwise impossible, n=2 single adjoint c derivative coefficient invariant ⇒ annihilates commutators ⇒ zero semisimple. Q0 invariant undifferentiated b² only, derivative caveat correct; Q1 formal exact and nilpotence QD via no zero divisor formal ℏ. Binding graph prescription is the complete specified twisted differential (no extrapolation to separately changed operator/counterterm scheme). Not physical fixed MOM all-order exactness or absence of flat contributions. Signed 944math.

Additional independent review: Narrow ACCEPT marked invariant b² additional section in exact prescribed polynomial operatope: n interactions and 2n physical b-c edges, b=2−n,c=0. n≥3 impossible, n1 one invariant adjoint b zero. n2 all outputs absent and no differentiated input, hence all λ_v=0 including dependent root; actual positive homogeneous 2n current form vanishes (binding polynomial graph prescription, no independent scalar contact from another scheme). Derivation does not imply individual colored products unchanged. Signed 944math.
