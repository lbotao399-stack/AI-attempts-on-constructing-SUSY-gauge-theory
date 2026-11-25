# 3. Why Lattice Supersymmetry Is Hard (and How This Project Attacks It)

*Prerequisite: [Primer 1](01-lattice-gauge-theory.md) and [Primer 2](02-supersymmetry-and-gluinos.md).*

If putting ordinary Yang–Mills theory on a lattice is a textbook procedure, why is **lattice supersymmetry** still an open frontier after decades of effort? The short answer is that discretizing spacetime clashes directly with the algebra of supersymmetry.

---

## 3.1 The No-Go Theorem: No Infinitesimal Translations, No Leibniz Rule

Recall the fundamental SUSY algebra:

$$\{ Q_\alpha, \bar{Q}_{\dot{\beta}} \} = 2 (\sigma^\mu)_{\alpha\dot{\beta}} P_\mu.$$

On a lattice with spacing $a$, continuous translation symmetry is broken down to discrete hops by integer multiples of $a$. There are **no infinitesimal translations** $P_\mu$ on a grid!

Equivalently, verifying that an interacting action is SUSY-invariant relies on the **Leibniz (product) rule** for derivatives, $\partial(fg) = (\partial f)g + f(\partial g)$, so that terms combine into a total derivative and vanish upon integration. On a lattice, finite differences $\Delta f(x) = \frac{f(x+a) - f(x)}{a}$ violate the Leibniz rule:

$$\Delta(fg)(x) = (\Delta f)(x)\, g(x) + f(x+a)\, (\Delta g)(x) \neq (\Delta f)g + f(\Delta g).$$

Because of this mismatch, a famous no-go theorem shows that you generally **cannot** keep exact, local, translation-invariant 4D $\mathcal{N}=1$ supersymmetry at finite lattice spacing $a > 0$.

**The strategy instead: Controlled Restoration.** Rather than demanding exact SUSY at finite $a$, we construct a well-defined lattice theory whose SUSY-breaking artifacts vanish in the continuum limit $a \to 0$, and then *prove* that the **SUSY Ward identities** (the quantum equations expressing conservation of the supercurrent $S_\mu$, i.e. $\langle \partial^\mu S_\mu(x)\, \mathcal{O}(y) \rangle = \text{contact terms}$) are restored as $a \to 0$.

---

## 3.2 Fermion Doubling vs. Chiral Symmetry

When you discretize the Dirac equation naively on a 4D lattice, you accidentally get $2^4 = 16$ fermion species instead of $1$—the infamous **fermion doubling problem**. There are two main ways to remove the extra 15 doublers, and each comes with a trade-off:

1. **Wilson fermions (add a second-derivative "Wilson term"):**
   - *Pros:* Completely ultra-local (only connects nearest neighbors), simple, and manifestly **reflection positive** (see §3.3).
   - *Cons:* The Wilson term explicitly breaks chiral symmetry, so quantum fluctuations generate an additive gluino mass. Since SUSY requires a *massless* gluino, you must fine-tune the bare mass $m_0$ to a critical value $m_{\text{crit}}(g)$ as $a \to 0$.
   - Amazingly, for pure $\mathcal{N}=1$ SYM (unlike theories with scalar fields!), **massless gluino = supersymmetry**: the Curci–Veneziano / Suzuki picture shows that tuning this *single* mass parameter is enough to restore SUSY in the continuum limit!

2. **Ginsparg–Wilson / Overlap / Cell-Blocked fermions:**
   - *Pros:* Preserves an exact lattice version of chiral symmetry, so $m = 0$ is protected automatically without fine-tuning the bare mass.
   - *Cons:* The Dirac operator is no longer strictly nearest-neighbor (it decays exponentially with distance, i.e., *exponentially local*), and checking positivity, locality, and Ward identities at finite spacing becomes much more intricate.

---

## 3.3 Reflection Positivity: Getting Back to Real Quantum Mechanics

Remember in Primer 1 that we Wick-rotated to Euclidean spacetime so the path integral looks like statistical mechanics? At the end of the day, we want a real **quantum mechanical Hilbert space** with positive-norm states ($\langle \psi | \psi \rangle \ge 0$) and a Hermitian Hamiltonian $H$.

The Euclidean condition that guarantees a positive-norm Hilbert space is **Osterwalder–Schrader reflection positivity**: if you reflect an observable $\mathcal{O}$ across a constant-time hyperplane ($\Theta \mathcal{O}$), then $\langle (\Theta \mathcal{O}) \, \mathcal{O} \rangle \ge 0$.

One more boundary-condition detail from thermal QFT:
- **Antiperiodic** fermion boundary conditions in Euclidean time compute an ordinary thermal trace $\operatorname{Tr}(e^{-\beta H})$.
- **Periodic** fermion boundary conditions compute a graded trace $\operatorname{Tr}((-1)^F e^{-\beta H})$ (the **Witten index**), where bosonic and fermionic states contribute with opposite signs. That is why negative expectation values can show up with periodic spinors—and why reflection positivity must be checked carefully!

---

## 3.4 How This Repository Attacks 4D $\mathcal{N}=1$ SYM

Because no single lattice formulation has solved everything yet, this repository actively develops and compares **three tracks** side-by-side under a unified 100-point milestone rubric (see [Primer 4](04-glossary-and-repo-guide.md)):

| Track | Core Idea | Big Strength | Current Main Open Problem |
|---|---|---|---|
| **Wilson–Majorana** *(40/100 — current frontrunner)* | Standard Wilson plaquette gauge action + Wilson Majorana gluino ($r=1$), analyzed via $3^4$ **block-spin renormalization group (RG)** steps. | Clean locality & positivity; strong recent progress on finite-cutoff UV integrals, 4-gluino interactions, and rough-field bounds. | **RG closure & critical tuning:** proving that integrating out one scale produces an effective theory that satisfies all input bounds for the next scale, then taking $a \to 0$. |
| **Native / Four-Corner** *(25–26/100)* | Fundamental-admissible links + reconstructed smooth gauge connection + cell-blocked/overlap Majorana gluino. *(Four-corner averages restore hypercubic rotation symmetry.)* | Exactly massless gluino by construction (no mass fine-tuning); exact topological charge sectors. | **Reflection positivity** subtleties and a **4th-order ($g^4$) relative obstruction** in the rigid quantum master equation. |
| **Joint BV Block** *(auxiliary)* | Analytic **Batalin–Vilkovisky (BV)** formulation (adding antifields/ghosts) around the vacuum. | Clean algebraic control of the classical & finite-volume quantum master equations near $A = 0$. | Matching this analytic local germ to the full non-perturbative compact Haar integral. |

---

## 3.5 What About `n4/` and `mssm/`?

Besides the main 4D $\mathcal{N}=1$ SYM program (`n1/`), the repo contains two earlier exploratory folders:
- **`n4/` (4D $\mathcal{N}=4$ SYM):** With 16 supercharges, you can perform a **topological twist** to combine Lorentz and internal symmetries so that *one* scalar supercharge $Q$ satisfies $Q^2 = 0$ (no $P_\mu$ on the right-hand side!). That sidesteps the Leibniz no-go theorem for that single $Q$ on the $A_4^*$ lattice—though making the path integral convergent while keeping the partition function nonzero turns out to be a subtle challenge.
- **`mssm/` (Minimal Supersymmetric Standard Model):** Adding scalar fields (like the Higgs) makes lattice SUSY much harder because scalars get quadratically divergent masses that require extra fine-tuning. The files in `mssm/` compute exact operator counts and Higgs-mass subtractions.

---

**Previous:** [← 2. Supersymmetry, Pure $\mathcal{N}=1$ SYM, and Majorana Pfaffians](02-supersymmetry-and-gluinos.md) · **Next:** [4. Plain-Language Glossary & Guide to This Repo →](04-glossary-and-repo-guide.md)
