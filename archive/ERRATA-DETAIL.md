# Errata detail: comparison with Huang's printed proof

This file belongs to the paper *Electrostatic skeletons of convex polygons: Huang's Conjecture 1.5 and Huang's Theorem 1.4*. Section 10 of the paper lists the five substantive points at which the proof of the paper's Theorem 1.3 departs from the printed argument of

- L. Huang, *Electrostatic skeletons and condition of strict descent*, preprint, [arXiv:2604.03861](https://arxiv.org/abs/2604.03861) (v1, 2026-04-04).

The full comparison with the printed proof has 23 items, numbered here in the order of Huang's text. Section 10 of the paper treats eight of them, items (5), (6), (11), (15), (16), (18), (20) and (22), in its points (1)--(5); this file lists the other fifteen below, together with a typographical remark on each of items (16) and (20). They are typographical slips in the printed text, printed statements that the proof in the paper does not use, and printed statements for which the paper gives its own argument, at the place indicated in each item.

Conventions:

- Statements called "Huang's" are those of the preprint above.
- All other cross-references (Lemma 7.2, Proposition 7.6, Section 9, and so on) are to the paper.
- "The proof above" means the proof of Theorem 1.3 in the paper.

## Where each of the 23 items is treated

| Item | Topic | Where it is treated |
| --- | --- | --- |
| (1) | Huang's Theorem 1.4, "each polygon" | Below. The reading is also stated after Theorem 1.3 in Section 1.3 of the paper. |
| (2) | Huang's Lemma 2.1, converse | Below |
| (3) | Huang's Lemma 2.3, proof | Below |
| (4) | Huang's Lemma 2.4 | Below |
| (5) | Huang's Lemma 4.1 | Section 10, item (1) |
| (6) | Remark after Huang's Lemma 4.1 | Section 10, item (1) |
| (7) | Huang's Proposition 4.2(2) | Below |
| (8) | Huang's Corollary 4.3, notation | Below |
| (9) | Huang's Lemma 4.4 | Below |
| (10) | Before Huang's Definition 5.1, typo | Below |
| (11) | Huang's Definition 5.1, Corollary 5.2, Lemma 5.3 | Section 10, item (2) |
| (12) | Huang's Definitions 5.1(3) and 5.9 at $t=0$ | Below |
| (13) | Huang's Lemma 5.3, first sentence of the proof | Below |
| (14) | Huang's Lemma 5.4 | Below |
| (15) | Huang's Proposition 5.5 | Section 10, item (3) |
| (16) | Huang's Lemma 5.6 | Section 10, item (4); a typo in its proof (the sentence beginning "In particular, this means that the sum of left turns") is below |
| (17) | Huang's Corollary 5.7 | Below |
| (18) | Before Huang's Corollary 5.8 | Section 10, item (3) |
| (19) | The tuple of $\partial\Omega$ | Below |
| (20) | Huang's Lemma 5.10 | Section 10, item (5); its last sentence (typos in the definition of $u$) is below |
| (21) | Huang's Lemma 5.11 | Below |
| (22) | Huang's Corollary 5.12, proof | Section 10, item (5) |
| (23) | Huang's Section 5.4 | Below |

## Items not treated in Section 10, and typographical remarks on items (16) and (20)

**(1) Huang's Theorem 1.4.** "Each polygon" is read as "each convex polygon", as in the rest of the paper.

**(2) Huang's Lemma 2.1, converse.** For the measure $\mu=-(2\pi)^{-1}\Delta f$, the function $U^\mu-f$ is harmonic on $\mathbb{C}$; it is constant only under a growth condition at $\infty$ (for $f=\mathrm{Re}(z)$ the measure is $0$). The proof above does not use the converse: Lemma 8.3(5) proves its own normalization at $\infty$.

**(3) Huang's Lemma 2.3, proof.** The representation of $U^\mu$ by an integral over $\partial O$ needs both Green terms,

```math
U^\mu(z)=\frac{1}{2\pi}\int_{\partial O}\left(k\,\partial_n\tilde g-\tilde g\,\partial_n k\right)\,ds,
```

with $k=\log(1/|z-\cdot|)$. This lemma is not used above.

**(4) Huang's Lemma 2.4.** Its proof gives Lemma 6.1. That $S_{i,j}$ is a single analytic curve is proved in the paper separately, as Lemma 6.3, with an argument of its own.

**(7) Huang's Proposition 4.2(2) and the text after it.** The chain of equalities should read $\gamma_{i,j}(t_{i,j})=\eta_{i,j}(t_{i,j})=m_{i,j}$, in types 2 and 4; in type 3 there is one branch. In "$g_i^{-1}([-t_{i,j},0])\cup g_i^{-1}([-t_{i,j},0])$" the second term has $g_j$. The "half-open subinterval" containing $t_{i,j}$ is the closed interval $[t_{i,j},g(p_{i,j})]$, in type 2 only (Corollary 6.6).

**(8) Huang's Corollary 4.3 and Section 5** use "$g_i^{-1}(-t)$" for several different sets. The proof above uses only (7.1), Corollary 6.6(2) and Lemma 7.2.

**(9) Huang's Lemma 4.4** and the statements before it about the limit of the corner angle are not used. An angle bound is needed only at a collapse, where Lemma 7.8 gives it.

**(10) Before Huang's Definition 5.1,** "$(t,\eta_{i,j},g_j,\gamma_{i,k})$" should be "$(t,\eta_{i,j},g_j,\gamma_{j,k})$".

**(12) Huang's Definition 5.1(3) and Definition 5.9 at $t=0$.** On the edge $L_j$, $\nabla g_j$ is the interior trace.

**(13) Huang's Lemma 5.3, proof, first sentence.** The domains of the branches are given by Corollary 6.6(3).

**(14) Huang's Lemma 5.4.** The monotonicity of the distance and the persistence of Condition (4) are Proposition 7.6(2), (3) and (5).

**(16) Huang's Lemma 5.6, proof, the sentence "In particular, this means that the sum of left turns at $\beta_1(t)$ and $\beta_K(t)$ ...".** The left turns should be taken at $\beta_1(t)$ and $\beta_{K-1}(t)$.

**(17) Huang's Corollary 5.7, proof.** "$k=k_1+2,k_1+2,\dots,k_2$" should be "$k=k_1+2,k_1+3,\dots,k_2$". The corollary (the non-crossing matching) is not used; the paper proves the non-crossing property that the construction needs, with an argument of its own, as Corollary 9.1 and Lemma 9.2(1), (2).

**(19) Huang's Sections 5.3 and 5.4, the tuple of $\partial\Omega$.** With $\boldsymbol g=(g_2,\dots,g_n,g_1)$, the tuple of branches is $(\gamma_{1,2},\dots,\gamma_{n-1,n},\gamma_{n,1},\gamma_{1,2})$.

**(20), last sentence. Huang's Lemma 5.10.** In the definition of $u$, "outside $(t_0,\beta_{i,j},g_j,\beta_{j,k})$" should be "outside $(t_0,\boldsymbol\beta,\boldsymbol g)$", "inside $(t_c,\beta_{i,j},g_j,\beta_{j,k})$" should be "inside $(t_c,\boldsymbol\beta,\boldsymbol g)$", and "$z\in SQ(t_0,\boldsymbol\beta,\boldsymbol g)$" should be "$z\in SQ(t_0,\beta_{i,j},g_j,\beta_{j,k})$".

**(21) Huang's Lemma 5.11.** That the sets $SQ$ are closed discs, and the overlaps on which the retractions are pasted, are proved in Lemma 8.3(1).

**(23) Huang's Section 5.4.** The hypotheses of his Corollary 5.12 for the children and for siblings, the finiteness of the process, and the count $2n-3$ are proved in Section 9.
