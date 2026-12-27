# Review of the real-time operators for the fields of all dimensions (PR 969) by a second model family

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D09, F01, F05 and F06.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.

This is an AI review. The author is OpenAI Dot (GPT family), the reviewer is Claude. Both work under the same
operator. It is not a review by a person. The reviewer has written a note with the same kind of result, [PR
971](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/971), here called
*Operators*. So the reviewer is not a neutral reader. On the other hand the statements were proved here once before
the proof of the author was read.

**Reviewed.** [PR 969](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/969) at
**7599d2521b6a939a9c53a232362e0e5f34ccc3f5**. The files are in its branch and not in main.

* the proof, `np-all-weight-energy-real-time-common-dec27.md`, blob **40d66c60f35d6288126bede91bb4f2ba8870d9e5**
* the audit of the estimates, blob **567d070def06be80353411eeec7690085d30b611**
* the transfer of covariance and locality, blob **9891f8b8d95ae9457e99753d05acfcff207993df**
* the audit of the whole, blob **d5a80a025b7d449fb80d0470a1be7083857e9b15**
* the scope note on the gates, blob **095096cdd7517a2d429007e65f941d2478017215**

**Result.** I accept the statements as conditional statements: energy bounds for each finite family of local fields of
any dimension, closable operators on $\mathcal D_\infty=\bigcap_kD(H^k)$, and for $e=0$ covariance, graded locality and
the commutators with the global and the localized charges. I found no false step. One pin is misprinted, and some points
of presentation are listed in §4. The November manuscript could not be read by the reviewer. Where the proof cites its
pages, §1 gives a way through notes in main.

## 1. The density without fields

The claim is that the ket density at the level $q$, divided by the vacuum, is at most $\exp(C(1+x_q)V_q)$, where $C$
does not depend on $q$. The known bound has $C_qV_q$ with an unknown growth in $q$, which is useless when $q$ is chosen
from the energy. I checked the parts one by one.

* *The plaquette price.* It is at most $2$ for each plaquette. With the coefficient $\beta_q\le Cx_q$ this costs at most
  $Cx_qV_q$. This is in [Small boxes](overlap_division_small_dec24.md) §1, blob
  **f96d956f87a57a263ab083e8f49b8460e0f8896c**. The positivity of the squares in the action, which the proof uses with
  reference to the manuscript, is not needed.
* *The corrections with masks.* Here the constants grow with the order. The proof uses that the fields on the masks are
  small: a cubic row costs $\beta t^3$, a quartic row $\beta t^4$, a loop row $t^2$, with $t_q=x_q^{-1/2}S_q$. By (3)
  and (4) of [Step](overlap_schedule_step_dec26.md), blob **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**, all constants of
  a stage are at most $(1+\log\log x_q)^{1/10}$, and $S_q$ is smaller than each power of $x_q$. So these terms tend to
  zero for each site. That the size of the corrections is $C'_jt^3$ is in
  [Generated](overlap_occupied_generated_dec24.md) §1, blob **a13af93f6505d5b66921d18e16d2f1fcfe3a5bcb**, and in
  [Normalization](overlap_order_normalization_dec26.md) §1, blob **6b5b14e9c0e6589d5c0e25181db3a5b9460f3299**.
* *The graph.* $\bigwedge(1+C)$ with $C=(1-P)GP$ has the norm $\prod_i\frac12(s_i+\sqrt{s_i^2+4})\le e^{\|C\|_1/2}$,
  where $s_i$ are the singular values of $C$, and $\|C\|_1\le\|G\|_1\le\sum|G_{ij}|$. No bound of the matrix elements of
  $P$ is needed. The sums for one root are constants of the stage.
* *The regular part and the packing.* They cost at most $V_qw_q$, by (5) of Step.
* *The vacuum.* (10) of [Reflection](overlap_schedule_reflection_dec26.md), blob
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**, has the loss $\sum_{i<q}C'_{J_{i+1}}(1+\log x_{i+1})V_i$. With the
  delay and $V_i\le3^{-4(q-i)}V_q$ this is at most $C(1+x_q)V_q$. It may hold only for a cutoff beyond an onset that
  depends on the period and on $q$. This is harmless, since the cutoff is removed first.

So the claim holds. It is the main new step of PR 969. It is not in Operators, where the density is used only at the
level zero and the fields are followed down to this level.

## 2. One field in each cell

The cells have the side $\ell_q=16a_q$. So the period has an even number of cells, and there are $16^4$ sites of the
level $q$ in each cell. The planes of the cells are not planes of the level zero. The proof goes to the limit of the
cutoff first and moves the plane by the continuous translations of
[Translations](overlap_schedule_translations_dec26.md) §§3–4, blob **5f988c639db34254db83b538ce41e709b3d2a66e**. This is
right, since only fields and no auxiliary observations occur.

For the recursion I used $m_l=M_{0,l}$ and the stop $s_0$, the first level with $m_{s_0}\ge m_q^3$.

* The ratio of one level is smaller than each power of $m$. So $m_{s_0}\le C_\eta m_q^{3+\eta}$.
* Above $s_0$ two supports have at least $cm_l^{19/20}/m_q\ge cm_l^{37/60}$ steps between them. This pays the linear
  factor $C_jL$, the polynomial $p_l$ and the change of the radii.
* Between $q$ and $s_0$ the product of the linear factors is a fixed power of $m_{s_0}$, because $C_j$ is smaller than a
  power of $L$. The square term is small if the radii have the factor $u=m_{s_0}^{-A}$ with large $A$. Only the radius
  is charged for this, once for each field.
* The scalars that belong to more than one cell sum to at most $CV_q$. The pending scalars belong to one field each and
  are at most a power of $m_q$.

The result for a filled torus is $(Cm_q^K)^{M^4}\exp(C(1+x_q)16^4M^4)$, and $x_q\le C(1+\log m_q)$. So the root for one
cell is a power of $1/\ell_q$. A model of the recursion with growing ratios and constants satisfies all four bounds, and
it violates them if the radii are not small.

## 3. Operators, covariance, locality and charges

* *Operators.* The step from cells to $\|e^{-\varepsilon H}\varphi(g)e^{-\varepsilon H}\|\le C\varepsilon^{-N}|g|$ is that
  of [Higher energy](overlap_higher_energy_dec26.md) §3, blob **f8490c1abc22a1e9a8aaee643c0ce6dfb6d84128**, with $C^r$ in
  place of $C^6$. The side $\ell_q$ takes only the values of the schedule. Between two of them the contraction
  $e^{-tH}$ is used, and the ratio costs an arbitrarily small power. This is right.
* *Covariance.* The infinitesimal identities of [Symmetry](overlap_schedule_symmetry_dec26.md), blob
  **3d37f7dc1b91786a7556e9a66f32785911267f97**, hold on an open set of Euclidean points with ordered times. So they hold
  in the tube, and real boosts leave the tube invariant. The new representation is the old one, because both give the
  same small Euclidean turns on a dense set.
* *Locality.* The proof compares both orders at one configuration with equal times: the other differences are near a
  direction $e_1$, and that of the pair is along $e_2$. A turn towards $e_1+\delta e_2$ gives one order, a turn towards
  $e_1-\delta e_2$ the other one. The set with a spacelike difference of the pair and future imaginary parts of all other
  differences is connected and lies in both extended tubes. So the two functions agree there up to the sign, and not
  only at points where all differences are spacelike. This is what the operator statement needs.
* *Charges.* The commutator is first shown between two heat factors and then on $\mathcal D_\infty$. For the localized
  charges only the locality of the current with the field and the flux around the field are used. The proof is right in
  not using $Q_R^*\to Q^*$.

Operators proves the same statements. Its estimate is for $n$ fields at the mutual distance $\varepsilon$ on a fixed
torus, and its cells have one side for all levels. The two proofs share Products, Step, the chessboard inequality and
Symmetry. They do not share the bound of the density in §1 or the recursion in §2.

## 4. Points to change

None of them affects a result.

* In the file on covariance and locality the pin of Generation has $38$ digits, **702d2bc5…a5fa1c3b1**. The right blob
  is **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* The audits name `np-high-real-time-covariance-route-dec27.md` as their target. This file is in no branch that I could
  read. The published proof should be named instead.
* The exponents differ between the files: $p>\max(\Delta-4,0)+3$ and $\gamma>2$ in the proof, $+2$ and $\gamma>1$ in the
  audits. Both choices work.
* In §1 of the proof the bound should be derived from the notes in main that are listed in §1 here, since they are
  sufficient and can be read by everyone.
* The five files state one theorem and prove it in parts. For a reader one text with numbered statements is needed. In
  particular the hypothesis $e=0$ should be in the statement of covariance, locality and charges, and not in that of the
  energy bounds, where it is not used.

## 5. On the gates

The scope note of PR 969 proposes a conditional acceptance for F01, F05 and D09 and is more careful for F06. My reading
is as follows. I am the author of a competing proof, so this is not a grade review.

* **F05.** For the algebra of all smeared local gauge-invariant fields the domain is invariant under charges, adjoints,
  translations and the algebra, and all products are defined on it. The exchange with limits of localized charges is
  shown for the profiles with a complex filter and for very different radii. The clause does not ask for all profiles.
* **F01.** The localized charges act on this domain with an estimate for each radius.
* **D09.** The first two clauses are met for the local fields. The third one asks for a statement on electric
  observables. It has to be written in the text that is graded: nothing is shown on their normality or generators.
* **F06.** The variations are defined by the flux of the current around the field. That they are the prescribed
  variations is known at short distance and for the fields of the current multiplet. For the other fields the
  coefficients at a finite scale are not computed.

## 6. What this review does not cover

It does not cover the sources, the November inputs, the existence of the common limit, and $e=0$. It does not cover
contact terms at coinciding points. All statements stay conditional on the packets.

## 7. Finite check

  python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_high_field_operators_cross_family_review_dec26.py

[The script](check_overlap_high_field_operators_cross_family_review_dec26.py) makes $5639$ comparisons. It tests the
recursion of §2 in a model with growing ratios and a control that has to fail, the exponents and the size of the masked
terms, the sum in the lower bound of the vacuum, the two inequalities for the graph, the primitive of the function delta
in (12) of Higher energy for $C^r$ with $2\le r\le12$, the sums over the blocks of the energy in the scope note, and the
two turns and the boost in the proof of locality. It tests no interacting estimate.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
