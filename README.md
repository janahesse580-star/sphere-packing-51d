# A certified three-point upper bound for sphere packing in dimension 51

**janahesse580** · Research preprint · 25 December 2026

[Paper (PDF)](paper/sphere-packing-51d.pdf) · [LaTeX](paper/sphere-packing-51d.tex) · [中文审查报告](paper/review-zh.pdf) · [Lean theorems](formal/SpherePacking51.lean) · [Reproduction guide](docs/verification.md)

We prove a strict upper bound on the supremal density of congruent balls in $\mathbb R^{51}$.

$$
\Delta_{51}<\frac{137005915158352377127049796865432314639}{10^{45}}
<1.37005915158353\times 10^{-7}.
$$

This holds for every radius $r>0$ and every set of centers with pairwise distances at least $2r$. Density is the limsup of the covered volume fraction in expanding balls. No lattice, periodicity or density limit is assumed.

## What changes

We use the cyclic inequality of [Cohn, de Laat and Salmon](https://arxiv.org/abs/2206.15373) and the angular matrices and three compact profiles from [Kravatskiy's 51-dimensional certificate](https://github.com/alexlegeartis/SpherePackings/tree/1b95e843f074417369fe054a00c3a4dc007db098/verifications/general51_jointp6_20261117). A new degree-115 radial Fourier pair, a gain factor and an adjusted origin vector eliminate the positive shell allowance. The proof checks the repeated-point conditions again after changing the origin vector.

| Reference objective | Strict interval for the relative decrease |
| --- | --- |
| Earlier public certificate, reconstructed before rounding | (0.00450061%, 0.00450062%) |
| Same certificate with its constant-block charge minimized for the fixed cross terms | (0.00450054%, 0.00450055%) |

These percentages compare upper bounds. The optimal packing density remains undetermined. The [dated comparison and search notes](docs/priority.md) describe the evidence and its limits.

## Verify locally

Use Python 3.11 or newer with assertions enabled. No third-party Python package or network access is needed.

```sh
python -B -S verify.py --bound-only
```

That command checks every finite condition for the new bound, including the full three-variable domain. It requires just [verify.py](verify.py), [cube.py](cube.py), [angular.json](data/angular.json) and [radial.json](data/radial.json) in the given layout. The analytic argument is in the paper.

For the new bound, both comparisons, the file manifest, the Lean input comparison and diagnostic tests, run

```sh
python -B -S audit/check.py
```

The [Lean 4 proof](formal/README.md) establishes the unrestricted theorem, including the analytic steps. From the repository root, with Git, Lean 4.37.0 and Lake available, run

```sh
cd formal
python -B -S build.py --cache
```

The first build needs the pinned dependencies. See the [verification guide](docs/verification.md) for optional source checks, proof export and kernel replays. Saved [run records](evidence/README.md) are provided for comparison.

## Attribution

The [source notes](PROVENANCE.md) identify prior mathematics, numerical inputs and third-party Lean files. OpenAI Codex provided substantial assistance with the research, implementation, verification and writing. This preprint has not undergone external peer review.

中文读者可从[四页中文报告](paper/review-zh.pdf)开始，查看上界的含义、严格比较、证明要点和复核步骤。
