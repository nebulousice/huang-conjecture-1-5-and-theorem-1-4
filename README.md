# Every convex polygon has an electrostatic skeleton

Paper title: *Electrostatic skeletons of convex polygons: Huang's Conjecture 1.5 and Huang's Theorem 1.4*.

Sukhraj Sachdeva, 2026-11-30. Zenodo: [10.5281/zenodo.24670760](https://doi.org/10.5281/zenodo.24670760).

This paper proves Huang's Conjecture 1.5 (the strict descent condition holds for every convex polygon). It also gives a complete proof of Huang's Theorem 1.4 ([arXiv:2604.03861](https://arxiv.org/abs/2604.03861)). Hence every convex polygon with n edges has an electrostatic skeleton, whose support is a union of at most 2n−3 compact arcs.

Companion paper (uniqueness): [10.5281/zenodo.24670754](https://doi.org/10.5281/zenodo.24670754).

## Files

- `paper1_existence.pdf`, `paper1_existence.tex`: the paper (42 pp).
- `archive/`: the unpacked `lean4_and_numerics_archive.zip`.
  - `archive/lean/` holds the Lean 4 sources for the kernel inequality and Lemma U (§5, Appendix A).
  - `archive/README.md` gives the build steps.
- `ERRATA-DETAIL.md`: the detailed comparison with the printed proof (§10).

## Lean check

```
cd archive/lean && lake exe cache get && lake build && lake env lean Verify.lean
```

Toolchain: Lean 4 v4.37.0-rc1. Mathlib revision: 8ec7bd8e5f837ab7e335374928e18341c4e9f385.

Expected result: the four declarations `kernel_deriv_neg`, `lemmaU`, `lemmaU_support` and `remarkU_support` depend only on `propext`, `Classical.choice` and `Quot.sound`. The reference output is in `archive/lean/Verify.out`.

Scope of the formalization: only the kernel inequality and Lemma U, with its remark, are machine-checked. The rest of the paper is written proof.

Disclosure: Human researcher assisted by AI systems during search, proof drafting, and verification. Internally audited and computationally verified, externally unrefereed.
